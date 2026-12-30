;; Copyright Will Cohen
;; SPDX-License-Identifier: EPL-1.0
;;
;; A Squint/CLJS port of tech.resource (techascent/tech.resource),
;; which is distributed under the Eclipse Public License v1.0.

(ns resource
  (:require [clojure.string :as string]))

(defonce ^:dynamic *resource-context* (atom #js []))

(defonce ^:dynamic *bound-resource-context?* false)

(def ^:dynamic *resource-debug-double-free* nil)

(defn set-debug-double-free!
  "Toggle duplicate-track detection (off by default). A setter exists
  because squint compiles ^:dynamic to a plain module var that an
  ES-module importer cannot `set!` directly."
  [enabled?]
  (set! *resource-debug-double-free* enabled?))

(defn stack-do-release [item]
  (when item
    (try
      (cond
        (fn? item) (item)
        (fn? (aget item js/Symbol.dispose))
        (.call (aget item js/Symbol.dispose) item)
        ;; The async disposer's Promise escapes uncaught: this try/catch
        ;; is synchronous, so a rejection surfaces to whoever keeps the
        ;; return value (or as an unhandledRejection at fire-and-forget
        ;; callsites). Draining pending async disposes is a consumer
        ;; concern — see clj-native/pool.cljc `flush-pending-disposes!`.
        (fn? (aget item js/Symbol.asyncDispose))
        (.call (aget item js/Symbol.asyncDispose) item)
        (fn? (.-close item))
        (.close item)
        :else (throw
               (js/Error. (str "item is not a function or disposable: " (type item)))))
      (catch :default e
        (try
          (js/console.warn (string/join " " [e "Failed to release" item]))
          (catch :default _
            (try
              (js/console.warn e "Failed to release" item)
              (catch :default _ nil))))))))

(defn stack-track
  "Low-level stack-mode tracker; prefer `track` for validation and
  dispatch. The 1-arity form tracks `item` as its own disposer, so item
  must be something stack-do-release can release: a function, or an
  object exposing [Symbol.dispose], [Symbol.asyncDispose], or .close()."
  ([item dispose-fn]
   (when (and *resource-debug-double-free*
              (some #(identical? item (first %)) @*resource-context*))
     (throw (ex-info "Duplicate track detected; this will result in a double free"
                     {:item item})))
   (when-not *bound-resource-context?*
     (js/console.log "Stack resource tracking used but no resource context bound.
This is probably a memory leak."))
   (.push @*resource-context* #js [item dispose-fn])
   item)
  ([item]
   (stack-track item item)))

(defn stack-ignore-resources
  "Ignore these resources for which pred returns true and do not track them.
  They will not be released unless added again with track"
  [pred]
  (loop [resources @*resource-context*]
    (let [retval   #js []
          leftover #js []]
      (dotimes [i (.-length resources)]
        (let [entry (aget resources i)]
          (if (pred (aget entry 0))
            (.push retval entry)
            (.push leftover entry))))
      (if-not (compare-and-set! *resource-context* resources leftover)
        (recur @*resource-context*)
        retval))))


(defn stack-ignore
  "Ignore specifically this resource."
  [item]
  (stack-ignore-resources #(identical? item %))
  item)


(defn stack-release
  "Release this resource and remove it from tracking.  Exceptions propagate to callers."
  [item]
  (when item
    (let [entries (stack-ignore-resources #(identical? item %))]
      (loop [i (dec (.-length entries))]
        (when (>= i 0)
          (stack-do-release (aget (aget entries i) 1))
          (recur (dec i)))))))


(defn stack-release-resource-seq
  "Release the [item dispose-fn] entries of a captured resource seq (e.g.
  a closeable context's entries) in LIFO order. Dispose errors are logged
  by stack-do-release, not surfaced to the caller."
  [res-ctx & {:keys [pred]}]
  (let [arr (if (array? res-ctx) res-ctx (js/Array.from res-ctx))]
    (loop [i (dec (.-length arr))]
      (when (>= i 0)
        (let [entry (aget arr i)]
          (when (or (nil? pred) (pred (aget entry 0)))
            (stack-do-release (aget entry 1))))
        (recur (dec i))))))


(defn stack-release-current-resources
  "Release tracked resources matching pred (default: all). Continues past
  a throwing dispose; errors are logged, not surfaced."
  ([pred]
   (let [pred (or pred (constantly true))
         leftover (stack-ignore-resources pred)]
     (stack-release-resource-seq leftover)))
  ([]
   (stack-release-current-resources (constantly true))))


(defn close-context
  "Idempotently release a closeable context's entries (LIFO). Also
  reachable as ctx.close() and ctx[Symbol.dispose]()."
  [ctx]
  (when-not (.-closed ctx)
    (set! (.-closed ctx) true)
    (stack-release-resource-seq @(.-entries ctx))
    (reset! (.-entries ctx) #js [])))


(defn make-closeable-context
  "Run body-fn under a fresh context, capturing tracked entries into the
  returned handle WITHOUT releasing them, for ES2023 `using` and for
  carrying a scope across async boundaries a dynamic var can't reach.
  Returns ctx (sync body) or Promise<ctx> (Promise body). Handle: .value
  (body return), .entries (atom of [item dispose-fn], LIFO on close),
  .closed, .close(), [Symbol.dispose]. JVM analogue: closeable! (sync).

  NOT safe under interleaved concurrent calls: squint compiles
  *resource-context* to a module global, so an overlapping context
  clobbers the binding. No consumer uses overlapping async contexts."
  [body-fn]
  (let [old-ctx *resource-context*
        old-bound? *bound-resource-context?*
        fresh-atom (atom #js [])
        restore! (fn []
                   (set! *resource-context* old-ctx)
                   (set! *bound-resource-context?* old-bound?))
        build-ctx (fn [value]
                    (let [ctx (js-obj)]
                      (set! (.-value ctx) value)
                      (set! (.-entries ctx) fresh-atom)
                      (set! (.-closed ctx) false)
                      (set! (.-close ctx) (fn [] (close-context ctx)))
                      (aset ctx js/Symbol.dispose (fn [] (close-context ctx)))
                      ctx))]
    (set! *resource-context* fresh-atom)
    (set! *bound-resource-context?* true)
    ;; The try wraps ONLY body-fn: build-ctx and the success-path restore!
    ;; run OUTSIDE it. On a throw/rejection the inner context is still
    ;; current, so stack-release-current-resources frees the inner entries;
    ;; once restore! has run, no catch can fire to release the outer context.
    ;; The async error handler is the second arg to `.then` (not a trailing
    ;; `.catch`) for the same reason — a throw from the success handler must
    ;; not be caught and mistaken for a body failure.
    (let [value (try
                  (body-fn)
                  (catch :default e
                    (try
                      (stack-release-current-resources)
                      (finally
                        (restore!)))
                    (throw e)))]
      (if (instance? js/Promise value)
        ;; restore! is chained AFTER body-fn's promise, so body-fn's own
        ;; .then continuations (queued first) still see the fresh atom —
        ;; async tracks land in the inner ctx, not the restored outer.
        (.then value
               (fn [resolved]
                 (restore!)
                 (build-ctx resolved))
               (fn [e]
                 (try
                   (stack-release-current-resources)
                   (finally
                     (restore!)))
                 (throw e)))
        (do (restore!) (build-ctx value))))))


(defn bind-and-execute
  "Bind a closeable context's entries as the current context for the
  duration of body-fn, so tracks inside attach to ctx and dispose on its
  close(). Throws if ctx is already closed. JVM analogue: with-bound!."
  [ctx body-fn]
  (when (.-closed ctx)
    (throw (ex-info "Cannot bind: closeable context is closed" {:ctx ctx})))
  (let [old-ctx *resource-context*
        old-bound? *bound-resource-context?*]
    (set! *resource-context* (.-entries ctx))
    (set! *bound-resource-context?* true)
    (try
      (body-fn)
      (finally
        (set! *resource-context* old-ctx)
        (set! *bound-resource-context?* old-bound?)))))


(def gc-finalization-registry (js/FinalizationRegistry. stack-do-release))

(defn gc-track-gc-only
  "Low-level gc-only tracker; prefer `track`. dispose-fn must NOT close
  over item, or item never becomes collectable and the registry never
  fires."
  [item dispose-fn]
  (.register gc-finalization-registry item dispose-fn)
  item)

(defn gc-track
  "Low-level combined (gc + stack, first-wins) tracker; prefer `track`.
  Despite the name this is NOT gc-only: it registers with both the
  FinalizationRegistry and the current stack context.

  Both the FR callback and stack-release invoke the same `wrapped` thunk,
  so the `fired?` CAS is what makes dispose run exactly once (first-wins).
  On that first run `wrapped` unregisters its token so a later GC can't
  re-enter. Single-path trackers don't need this — their store is walked
  once and FR fires once per registration."
  [item dispose-fn]
  (let [token #js {}
        fired? (atom false)
        wrapped (fn []
                  (when (compare-and-set! fired? false true)
                    (.unregister gc-finalization-registry token)
                    (dispose-fn)))]
    (.register gc-finalization-registry item wrapped token)
    (stack-track wrapped wrapped)
    item))

(defn track-impl
  [item dispose-fn track-type]
  (case track-type
        "gc" (gc-track-gc-only item dispose-fn)
        "stack" (stack-track item dispose-fn)
        "gc_and_stack" (gc-track item dispose-fn)))

(defn in-stack-resource-context?
  "Returns true if the current running code is inside a stack
  resource context."
  []
  *bound-resource-context?*)

(defn ^:no-doc normalize-track-type
  [track-type]
  (let [track-type (or track-type "auto")]
    (cond
      (= track-type "auto")
      (if (in-stack-resource-context?)
        "stack"
        "gc")
      (string? track-type)
      track-type
      ;; An array is a JSON-safe spelling of a set; wrapping in js/Set
      ;; makes order and duplicates irrelevant.
      (or (array? track-type) (instance? js/Set track-type))
      (let [s (js/Set. track-type)]
        (cond
          (and (.has s "gc") (.has s "stack")) "gc_and_stack"
          (.has s "gc") "gc"
          (.has s "stack") "stack"
          :else track-type))
      :else
      track-type)))


(defn track
  "Track a resource for cleanup. Public entry point; validates and
  dispatches. Options is a JS object with keys `tracktype` and `disposefn`.
  A function item self-disposes (no disposefn needed); a gc disposefn must
  NOT reference item. Tracking on \"stack\"/\"auto\" with no context open
  warns, since it guarantees a leak.

  `tracktype` (default \"auto\"); arrays and JS Sets are interchangeable,
  and \"gc_and_stack\" is internal, not a public value:
     * \"gc\"            - cleanup just after item is garbage collected.
     * \"stack\"         - cleanup when the open stack context closes.
     * \"auto\"          - stack if a context is open, else gc.
     * [\"gc\" \"stack\"]  - first-wins; stack release unregisters the gc
                          path so dispose fires exactly once."
  ([item keymap]
   (let [keymap (or keymap #js {})
         track-type (.-tracktype keymap)
         dispose-fn (.-disposefn keymap)
         track-type (normalize-track-type track-type)]
     (when (and (or (= track-type "gc") (= track-type "gc_and_stack"))
                (not dispose-fn))
       (throw (ex-info "gc track types must have a dispose function that does *not*
reference item."
                       {:item item
                        :track-type track-type})))
     (let [dispose-fn (or dispose-fn item)]
       (when-not (fn? dispose-fn)
         (throw (ex-info
                   "The dispose method must be a clojurescript function."
                         {:dispose-fn dispose-fn})))
       (track-impl item dispose-fn track-type))))
  ([item]
   (track item nil)))


(defn releasing-fn
  "Run body-fn with a fresh resource context bound; release every tracked
  resource (LIFO) on return or throw, and return body-fn's value. The
  callable analogue of tech.resource's `releasing!` macro: squint macros
  can't expand across a compiled-module import, so JS consumers wrap their
  body in a thunk instead. Dynamic vars are saved/restored by hand because
  squint compiles ^:dynamic to a plain module var."
  [body-fn]
  (let [old-ctx *resource-context*
        old-bound? *bound-resource-context?*]
    (set! *resource-context* (atom #js []))
    (set! *bound-resource-context?* true)
    (try
      (body-fn)
      (finally
        (try
          (stack-release-current-resources)
          (finally
            (set! *resource-context* old-ctx)
            (set! *bound-resource-context?* old-bound?)))))))


(defn chain-resources
  "Pin old-resource alive until new-resource is gc'd, by registering a
  gc-dispose on new-resource that holds old-resource. Costly and a false-OOM
  risk: the link breaks only after a GC run, so freeing a chain of depth N
  takes N runs and code can outpace the collector. Prefer a back-pointer
  (member field or metadata) to the parent instead."
  [new-resource old-resource]
  (gc-track-gc-only new-resource (constantly old-resource)))
