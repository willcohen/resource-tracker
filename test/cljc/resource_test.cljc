;; Copyright Will Cohen
;; SPDX-License-Identifier: EPL-1.0
;;
;; resource-tracker parity tests: mirror tech.resource's five deftests
;; case-for-case (resource_test.clj + gc_resource_test.clj) to confirm the
;; Squint/CLJS port preserves JVM behaviour, then a :cljs-only section for
;; JS-specific surface with no JVM analogue (FinalizationRegistry GC,
;; Symbol.dispose/asyncDispose, make-closeable-context, identity-vs-= match).
;;
;;   :clj  leg: npm run test:parity:clj   (tech.resource 5.09 from Clojars)
;;   :cljs leg: npm test                  (squint-compiles, node --expose-gc)

(ns resource-test
  #?(:clj
     (:require [tech.v3.resource :as resource]
               [tech.v3.resource.stack :as stack]
               [clojure.test :refer [deftest is testing]])
     :cljs
     (:require ["../../resource.mjs" :as resource]
               [cljs.test :as t :refer [deftest is]])))

;; Cross-runtime adapters: tech.resource takes Clojure option maps
;; ({:track-type :stack ...}); resource-tracker takes JS objects
;; (#js {:tracktype "stack" ...}). Each adapter builds the right shape.
;;
;; tech.resource's verbs (stack-resource-context, releasing!) are macros.
;; Squint macros do not survive a cross-module require — the .mjs export is
;; the compiled function body, not a macro — so :cljs drives the equivalent
;; contracts through the defn thunk forms (releasing-fn, bind-and-execute).

(defn stack-opts
  [dispose-fn]
  #?(:clj  {:track-type :stack :dispose-fn dispose-fn}
     :cljs #js {:tracktype "stack" :disposefn dispose-fn}))

(defn gc-opts
  [dispose-fn]
  #?(:clj  {:track-type :gc :dispose-fn dispose-fn}
     :cljs #js {:tracktype "gc" :disposefn dispose-fn}))

(defn gc-and-stack-opts
  [dispose-fn]
  #?(:clj  {:track-type [:gc :stack] :dispose-fn dispose-fn}
     :cljs #js {:tracktype #js ["gc" "stack"] :disposefn dispose-fn}))

(defn track*
  "Cross-runtime tech.v3.resource/track."
  [item opts]
  #?(:clj  (resource/track item opts)
     :cljs (.track resource item opts)))

(defn with-stack-context*
  "Run `body-fn` inside a freshly-bound stack resource context, releasing
   tracked resources in LIFO at exit. Cross-runtime analogue of
   tech.resource/stack-resource-context."
  [body-fn]
  #?(:clj  (resource/stack-resource-context (body-fn))
     :cljs (.releasing_fn resource body-fn)))

(defn normalize-track*
  [t]
  #?(:clj  (resource/normalize-track-type t)
     :cljs (.normalize_track_type resource t)))

;; tech.resource returns Clojure keyword sets like #{:stack}; resource-tracker
;; returns plain JS strings like "stack". Encode both in reader-conditional
;; literals so each leg asserts its native shape.

(def stack-tag    #?(:clj #{:stack}    :cljs "stack"))
(def gc-tag       #?(:clj #{:gc}       :cljs "gc"))
(def auto-arg     #?(:clj :auto        :cljs "auto"))

;; Mirror: resource_test.clj/basic-resource-management
(deftest basic-resource-management
  (let [result-atom (atom 1)]
    (with-stack-context*
      (fn []
        (let [f (fn [] (swap! result-atom dec))]
          (track* f (stack-opts f)))))
    (is (= 0 @result-atom) "stack-tracked disposer fired on context exit"))

  (let [result-atom (atom [])
        test-data  (range 5)
        ;; :clj uses the return-resource-seq macro directly; :cljs uses
        ;; make-closeable-context (the function analogue), reading entries
        ;; and value off the returned handle.
        result #?(:clj  (let [{:keys [resource-seq return-value]}
                              (stack/return-resource-seq
                               (->> test-data
                                    (map (fn [idx]
                                           (let [f (fn []
                                                     (swap! result-atom conj idx))]
                                             (resource/track f (stack-opts f))
                                             idx)))
                                    doall))]
                          {:resource-seq resource-seq
                           :return-value return-value})
                  :cljs (let [ctx (.make_closeable_context
                                   resource
                                   (fn []
                                     (doseq [idx test-data]
                                       (let [f (fn []
                                                 (swap! result-atom conj idx))]
                                         (.stack_track resource f f)))
                                     test-data))]
                          {:resource-seq (.-entries ctx)
                           :return-value (.-value ctx)
                           :ctx ctx}))]
    (is (= (vec test-data) (vec (:return-value result)))
        "return value preserved")
    (is (= [] @result-atom)
        "disposers do not fire until release")
    #?(:clj  (stack/release-resource-seq (:resource-seq result))
       :cljs (when-let [ctx (:ctx result)] (.close ctx)))
    (is (= [4 3 2 1 0] @result-atom)
        "release order is LIFO")))

;; Mirror: resource_test.clj/java-closeable-are-resources. JVM-only:
;; java.io.Closeable has no CLJS equivalent; the [Symbol.dispose] analogue
;; is covered by cljs-stack-release-disposes-symbol-dispose below.
#?(:clj
   (deftest java-closeable-are-resources
     (let [test-atom (atom 0)]
       (resource/stack-resource-context
        (resource/track (reify java.io.Closeable
                          (close [_this]
                            (swap! test-atom inc)))
                        {:track-type :stack}))
       (is (= 1 @test-atom)
           "Closeable.close was invoked on context exit"))))

;; Mirror: resource_test.clj/releasing!. :clj calls the releasing! macro on a
;; Closeable; :cljs uses releasing-fn on a [Symbol.dispose] object (the macro
;; can't cross the .mjs boundary). Both assert the disposer fires once.
(deftest releasing!
  (let [test-atom (atom 0)]
    #?(:clj  (resource/releasing!
              (resource/track (reify java.io.Closeable
                                (close [_this] (swap! test-atom inc)))
                              {:track-type :stack}))
       :cljs (.releasing_fn resource
                            (fn []
                              (let [handle #js {}]
                                (aset handle (.-dispose js/Symbol)
                                      (fn [] (swap! test-atom inc)))
                                (.stack_track resource handle)))))
    (is (= 1 @test-atom)
        "releasing! / releasing-fn fires the Closeable disposer exactly once")))

;; Mirror: resource_test.clj/auto-resource-context
(deftest auto-resource-context
  (is (= gc-tag (normalize-track* auto-arg))
      "outside a stack context, :auto resolves to :gc")
  (with-stack-context*
    (fn []
      (is (= stack-tag (normalize-track* auto-arg))
          "inside a stack context, :auto resolves to :stack"))))

(deftest falsy-tracked-items-release
  (let [fired (atom 0)]
    (with-stack-context*
      (fn []
        (track* false (stack-opts #(swap! fired inc)))
        (track* nil (stack-opts #(swap! fired inc)))))
    (is (= 2 @fired)
        "false and nil tracked items both release when the stack context exits")))

;; Mirror: gc_resource_test.clj/gc-resources. :clj-only: it drives
;; (System/gc) + (Thread/sleep), which V8 can't replicate deterministically.
;; CLJS GC is exercised by the --expose-gc tests in the :cljs-only section.
#?(:clj
   (deftest gc-resources
     (testing "System.gc cleans up the things"
       (let [counter (atom 0)]
         (let [create-fn (fn []
                           (swap! counter inc)
                           (resource/track (Object.)
                                           {:dispose-fn #(swap! counter dec)
                                            :track-type :gc}))]
           (->> (repeatedly 100 #(create-fn))
                dorun)
           (is (= 100 @counter))
           (System/gc)
           (Thread/sleep 100)
           (is (= 0 @counter)))
         (System/gc)
         (is (= 0 @counter))))
     (testing "resource context and system.gc work together"
       (let [counter (atom 0)]
         (resource/stack-resource-context
          (let [create-fn (fn []
                            (swap! counter inc)
                            (resource/track (Object.)
                                            {:dispose-fn #(swap! counter dec)
                                             :track-type [:gc :stack]}))
                objects   (vec (repeatedly 100 #(create-fn)))]
            (is (= 100 @counter))
            (System/gc)
            (Thread/sleep 100)
            (is (= 100 @counter))
            objects))
         (is (= 0 @counter))
         (System/gc)
         (Thread/sleep 100)
         (is (= 0 @counter))))
     (testing "gc-only resources get cleaned up"
       (let [counter (atom 0)]
         (let [create-fn (fn []
                           (swap! counter inc)
                           (resource/track (Object.)
                                           {:dispose-fn #(swap! counter dec)
                                            :track-type :gc}))
               _objects  (vec (repeatedly 10 #(create-fn)))]
           (is (= 10 @counter))
           nil)
         (System/gc)
         (Thread/sleep 100)
         (is (= 0 @counter))))))

;; CLJS-only behaviour: JS surface with no tech.resource analogue
;; (FinalizationRegistry GC, Symbol.dispose/asyncDispose, the
;; make-closeable-context handle, identity-vs-= match). GC fires are
;; asserted behaviourally against a real --expose-gc collection.
#?(:cljs
   (do

     (defn cleanup! []
       (.stack_release_current_resources resource))

     (defn threw? [f]
       (try (f) false (catch :default _ true)))

     (defn gc-available? []
       (fn? (.-gc js/globalThis)))

     (defn ^:async yield-macrotask! []
       (await (js/Promise. (fn [r] (js/setImmediate r)))))

     (defn ^:async drain-gc!
       "Force GC and drain macrotasks up to max-cycles times or until done?
        returns true. V8 GC + FinalizationRegistry timing is non-deterministic,
        so loop rather than relying on a single gc() cycle."
       [max-cycles done?]
       (loop [cycle 0]
         (when (and (< cycle max-cycles) (not (done?)))
           ((.-gc js/globalThis))
           (await (yield-macrotask!))
           (await (yield-macrotask!))
           (recur (inc cycle)))))

     ;; Hoisted so the tracked item is dropped when this frame returns and
     ;; the test's own (async) frame never retains it.
     (defn register-gc-only! [disposed]
       (let [item #js {:id "gc-only-collect"}]
         (.gc_track_gc_only resource item (fn [] (swap! disposed inc)))
         nil))

     (defn register-combined-gc-path! [disposed]
       (let [item #js {:id "combined-collect"}]
         (.gc_track resource item (fn [] (swap! disposed inc)))
         nil))

     ;; --- stack release / ignore match by identity, not squint = (value) ---

     (deftest cljs-stack-release-matches-by-identity
       (cleanup!)
       (let [disposed (atom [])
             a #js {:id "same"}
             b #js {:id "same"}]
         (.stack_track resource a (fn [] (swap! disposed conj "a")))
         (.stack_track resource b (fn [] (swap! disposed conj "b")))
         (.stack_release resource a)
         (is (= ["a"] @disposed)
             "releasing a disposes only a, not the distinct value-equal b")
         (cleanup!)
         (is (= ["a" "b"] @disposed) "b stayed tracked and disposes on cleanup")))

     (deftest cljs-stack-ignore-matches-by-identity
       (cleanup!)
       (let [disposed (atom [])
             a #js {:id "x"}
             b #js {:id "x"}]
         (.stack_track resource a (fn [] (swap! disposed conj "a")))
         (.stack_track resource b (fn [] (swap! disposed conj "b")))
         (.stack_ignore resource a)
         (cleanup!)
         (is (= ["b"] @disposed)
             "ignoring a leaves the distinct value-equal b tracked")))

     ;; --- stack release basics ---

     (deftest cljs-stack-release-calls-dispose-fn-not-item
       (cleanup!)
       (let [disposed (atom 0)
             item #js {:id "pj"}]
         (.stack_track resource item (fn [] (swap! disposed inc)))
         (.stack_release resource item)
         (is (= 1 @disposed) "dispose-fn fired, not the item")))

     (deftest cljs-stack-release-untracked-noop
       (cleanup!)
       (let [disposed (atom 0)
             tracked #js {:id "tracked"}]
         (.stack_track resource tracked (fn [] (swap! disposed inc)))
         (.stack_release resource #js {:id "untracked"})
         (is (= 0 @disposed)
             "releasing an untracked item disposes nothing; the tracked item is untouched")
         (.stack_release resource tracked)
         (is (= 1 @disposed)
             "the genuinely-tracked item still releases afterward")))

     (deftest cljs-dispose-throw-does-not-block-later
       (cleanup!)
       (let [disposed (atom [])]
         (.stack_track resource #js {:id "a"} (fn [] (swap! disposed conj "a")))
         (.stack_track resource #js {:id "b"} (fn []
                                                (swap! disposed conj "b")
                                                (throw (js/Error. "boom"))))
         (.stack_track resource #js {:id "c"} (fn [] (swap! disposed conj "c")))
         (cleanup!)
         (is (= ["c" "b" "a"] @disposed)
             "a throwing dispose is logged but does not block later disposes")))

     ;; --- debug double-free ---

     (deftest cljs-debug-double-free-on-throws
       (cleanup!)
       (.set_debug_double_free_BANG_ resource true)
       (let [item #js {:id "dup"}]
         (.stack_track resource item (fn []))
         (is (threw? (fn [] (.stack_track resource item (fn []))))
             "second track of the same item throws when debug is on"))
       (.set_debug_double_free_BANG_ resource false)
       (cleanup!))

     (deftest cljs-debug-double-free-off-accepts
       (cleanup!)
       (let [item #js {:id "dup-silent"}]
         (.stack_track resource item (fn []))
         (is (false? (threw? (fn [] (.stack_track resource item (fn [])))))
             "duplicate track is silently accepted with debug off")
         (cleanup!)))

     ;; --- track() dispatch ---

     (deftest cljs-track-no-opts-throws
       (cleanup!)
       (let [err (atom nil)]
         (try (.track resource #js {:id "no-opts"})
              (catch :default e (reset! err e)))
         (is (some? @err) "track(item) with no opts throws")
         (is (.includes (str (.-message @err)) "gc track")
             "the throw is resource-tracker's gc-needs-a-dispose-fn validation, not an incidental error")))

     (deftest cljs-track-explicit-stack
       (cleanup!)
       (let [disposed (atom 0)]
         (.track resource #js {:id "explicit"}
                 #js {:tracktype "stack" :disposefn (fn [] (swap! disposed inc))})
         (cleanup!)
         (is (= 1 @disposed) "explicit stack opts dispose on cleanup")))

     (deftest cljs-track-combined-array-stack-arm
       (cleanup!)
       (let [disposed (atom 0)]
         (.track resource #js {:id "combined"}
                 #js {:tracktype #js ["gc" "stack"]
                      :disposefn (fn [] (swap! disposed inc))})
         (cleanup!)
         (is (= 1 @disposed) "combined [gc stack] disposes on stack release")))

     (deftest cljs-track-single-element-vector-stack
       (cleanup!)
       (let [disposed (atom 0)]
         (.track resource #js {:id "single"}
                 #js {:tracktype #js ["stack"] :disposefn (fn [] (swap! disposed inc))})
         (cleanup!)
         (is (= 1 @disposed) "single-element [stack] disposes on cleanup")))

     ;; --- error message carries the item type (CHANGELOG fix) ---

     (deftest cljs-stack-do-release-error-message-has-type
       (cleanup!)
       (let [orig (.-warn js/console)
             captured (atom nil)]
         (set! (.-warn js/console) (fn [msg] (reset! captured (str msg))))
         (try
           (.stack_do_release resource #js {:id "not-disposable"})
           (finally (set! (.-warn js/console) orig)))
         (is (some? @captured) "a non-disposable item logs a warning")
         (is (.includes @captured "not a function or disposable")
             "the warning carries the str-built message, not a dropped Error arg")))

     ;; --- leak warning when tracking outside a bound context ---

     (deftest cljs-stack-track-outside-context-warns
       (let [orig (.-log js/console)
             captured (atom nil)]
         (cleanup!)
         (set! (.-log js/console) (fn [msg] (reset! captured (str msg))))
         (try
           (.stack_track resource #js {} (fn []))
           (finally
             (set! (.-log js/console) orig)
             (cleanup!)))
         (is (some? @captured) "stack-track with no bound context logs")
         (is (.includes @captured "memory leak")
             "the log warns that an unbound stack track is probably a leak")))

     ;; --- disposable-protocol dispatch ---

     (deftest cljs-stack-release-disposes-close-method
       (cleanup!)
       (let [closed (atom 0)
             handle #js {}]
         (set! (.-close handle) (fn [] (swap! closed inc)))
         (.stack_track resource handle)
         (.stack_release resource handle)
         (is (= 1 @closed) ".close() is invoked for a Closeable-shaped item")))

     (deftest cljs-stack-release-disposes-symbol-dispose
       (cleanup!)
       (let [disposed (atom 0)
             handle #js {}]
         (aset handle (.-dispose js/Symbol) (fn [] (swap! disposed inc)))
         (.stack_track resource handle)
         (.stack_release resource handle)
         (is (= 1 @disposed) "[Symbol.dispose] is invoked")))

     ;; --- make-closeable-context (sync) ---

     (deftest cljs-closeable-context-sync-binds-and-captures
       (cleanup!)
       (let [ctx (.make_closeable_context resource
                                          (fn []
                                            (is (true? (.in_stack_resource_context_QMARK_ resource))
                                                "body sees a bound context")
                                            "hello"))]
         (is (= "hello" (.-value ctx)) "ctx.value carries the body return")
         (is (false? (.-closed ctx)))
         (is (false? (.in_stack_resource_context_QMARK_ resource))
             "outside: unbound again")))

     (deftest cljs-closeable-context-holds-then-releases-lifo
       (cleanup!)
       (let [order (atom [])
             ctx (.make_closeable_context resource
                                          (fn []
                                            (.stack_track resource #js {:id "a"} (fn [] (swap! order conj "a")))
                                            (.stack_track resource #js {:id "b"} (fn [] (swap! order conj "b")))
                                            nil))]
         (is (= [] @order) "tracks are held, not yet disposed")
         (.close_context resource ctx)
         (is (= ["b" "a"] @order) "close_context releases LIFO")
         (is (true? (.-closed ctx)))))

     (deftest cljs-closeable-context-idempotent
       (cleanup!)
       (let [disposed (atom 0)
             ctx (.make_closeable_context resource
                                          (fn [] (.stack_track resource #js {} (fn [] (swap! disposed inc))) nil))]
         (.close_context resource ctx)
         (.close_context resource ctx)
         (is (= 1 @disposed) "second close is a no-op")))

     (deftest cljs-closeable-context-close-aliases
       (cleanup!)
       (let [a (atom 0)
             b (atom 0)
             ctx1 (.make_closeable_context resource
                                           (fn [] (.stack_track resource #js {} (fn [] (swap! a inc))) nil))
             ctx2 (.make_closeable_context resource
                                           (fn [] (.stack_track resource #js {} (fn [] (swap! b inc))) nil))]
         (.close ctx1)
         ((aget ctx2 (.-dispose js/Symbol)))
         (is (= 1 @a) "ctx.close() releases")
         (is (= 1 @b) "ctx[Symbol.dispose]() releases")))

     (deftest cljs-closeable-context-sync-body-throw-restores
       (cleanup!)
       (let [disposed (atom [])
             before (.in_stack_resource_context_QMARK_ resource)]
         (is (threw? (fn []
                       (.make_closeable_context
                        resource
                        (fn []
                          (.stack_track resource #js {:id "sync-inner"}
                                        (fn [] (swap! disposed conj "sync-inner")))
                          (throw (js/Error. "sync boom"))))))
             "a synchronously-throwing body propagates")
         (is (= ["sync-inner"] @disposed)
             "inner-tracked resource released on synchronous body throw")
         (is (= before (.in_stack_resource_context_QMARK_ resource))
             "outer bound flag restored after a synchronous body throw")))

     ;; --- bind-and-execute ---

     (deftest cljs-bind-and-execute-appends
       (cleanup!)
       (let [order (atom [])
             ctx (.make_closeable_context resource
                                          (fn [] (.stack_track resource #js {:id "initial"}
                                                               (fn [] (swap! order conj "initial"))) nil))]
         (.bind_and_execute resource ctx
                            (fn [] (.stack_track resource #js {:id "appended"}
                                                 (fn [] (swap! order conj "appended")))))
         (.close_context resource ctx)
         (is (= ["appended" "initial"] @order) "appended entry disposes first (LIFO)")))

     (deftest cljs-bind-and-execute-closed-throws
       (cleanup!)
       (let [ctx (.make_closeable_context resource (fn [] nil))]
         (.close_context resource ctx)
         (is (threw? (fn [] (.bind_and_execute resource ctx (fn []))))
             "binding a closed context throws")))

     (deftest cljs-bind-and-execute-restores-on-throw
       (cleanup!)
       (let [ctx (.make_closeable_context resource (fn [] nil))]
         (is (false? (.in_stack_resource_context_QMARK_ resource))
             "precondition: module scope is unbound before bind-and-execute")
         (is (threw? (fn [] (.bind_and_execute resource ctx
                                               (fn [] (throw (js/Error. "body boom"))))))
             "body throw propagates")
         (is (false? (.in_stack_resource_context_QMARK_ resource))
             "outer bound flag is restored to false even when the body throws")
         (.close_context resource ctx)))

     ;; --- async dispose surface ---

     (deftest ^:async cljs-stack-do-release-returns-async-dispose-promise
       (cleanup!)
       (let [resolved (atom false)
             handle #js {}]
         (aset handle (.-asyncDispose js/Symbol)
               (fn [] (js/Promise. (fn [res]
                                     (js/setImmediate
                                      (fn [] (reset! resolved true) (res 42)))))))
         (let [ret (.stack_do_release resource handle)]
           (is (instance? js/Promise ret)
               "stack-do-release on a Symbol.asyncDispose item returns the Promise")
           (is (false? @resolved) "not resolved synchronously")
           (let [v (await ret)]
             (is (= 42 v) "awaited Promise yields the disposer return value")
             (is (true? @resolved))))))

     (deftest ^:async cljs-async-dispose-rejection-is-catchable
       (cleanup!)
       ;; Documents the known gap: a rejected Symbol.asyncDispose escapes
       ;; stack-do-release's synchronous try/catch as the returned Promise.
       ;; At the fire-and-forget stack-release callsites that Promise is
       ;; discarded (an unhandledRejection); a caller that keeps the return
       ;; value can catch it, as asserted here.
       (let [handle #js {}
             caught (atom nil)]
         (aset handle (.-asyncDispose js/Symbol)
               (fn [] (js/Promise.reject (js/Error. "async dispose boom"))))
         (let [ret (.stack_do_release resource handle)]
           (is (instance? js/Promise ret))
           (await (.catch ret (fn [e] (reset! caught e))))
           (is (some? @caught)
               "the rejection is observable to a caller that keeps the Promise")
           (is (= "async dispose boom" (.-message @caught))))))

     ;; --- make-closeable-context (async body) ---

     (deftest ^:async cljs-closeable-context-async-body-inner-ctx
       (cleanup!)
       (let [disposed (atom [])
             ctx-promise (.make_closeable_context resource
                                                  ^:async (fn []
                                                            (await (js/Promise.resolve))
                                                            (.stack_track resource #js {:id "async-x"}
                                                                          (fn [] (swap! disposed conj "async-x")))
                                                            "async-result"))]
         (is (instance? js/Promise ctx-promise)
             "async body-fn makes make-closeable-context return Promise<ctx>")
         (let [ctx (await ctx-promise)]
           (is (= "async-result" (.-value ctx)))
           (is (false? (.-closed ctx)))
           (.close_context resource ctx)
           (is (= ["async-x"] @disposed)
               "async-tracked resource was held by the inner ctx until close")
           (is (false? (.in_stack_resource_context_QMARK_ resource))
               "outer scope restored after the async body settles"))))

     (deftest ^:async cljs-closeable-context-rejected-body-restores
       (cleanup!)
       (let [disposed (atom [])
             before (.in_stack_resource_context_QMARK_ resource)
             ctx-promise (.make_closeable_context resource
                                                  ^:async (fn []
                                                            (await (js/Promise.resolve))
                                                            (.stack_track resource #js {:id "inner-rej"}
                                                                          (fn [] (swap! disposed conj "inner-rej")))
                                                            (throw (js/Error. "body rejected"))))
             caught (atom nil)]
         (is (instance? js/Promise ctx-promise))
         (await (.catch ctx-promise (fn [e] (reset! caught e))))
         (is (some? @caught) "rejection propagates")
         (is (= "body rejected" (.-message @caught)) "original error preserved")
         (is (= ["inner-rej"] @disposed) "inner track fired before the rejection")
         (is (= before (.in_stack_resource_context_QMARK_ resource))
             "outer bound flag restored on the rejection path")))

     ;; --- combined first-wins, exactly-once via stack (no GC needed) ---

     (deftest cljs-combined-exactly-once-across-many
       (cleanup!)
       (let [n 50
             total (atom 0)]
         (.releasing_fn resource
                        (fn [] (dotimes [_ n]
                                 (.gc_track resource #js {} (fn [] (swap! total inc))))))
         (is (= n @total) "every combined item disposed exactly once via stack release")
         (.stack_release_current_resources resource)
         (is (= n @total) "a second cleanup does not re-fire already-released entries")))

     ;; --- real --expose-gc collection (self-skips without it) ---

     (deftest ^:async cljs-gc-only-fires-on-real-collection
       (if-not (gc-available?)
         (is true "skipped: --expose-gc required")
         (let [disposed (atom 0)]
           (register-gc-only! disposed)
           (await (drain-gc! 12 (fn [] (pos? @disposed))))
           (is (= 1 @disposed)
               "gc-only dispose fires once after a real collection"))))

     (deftest ^:async cljs-combined-fires-via-gc-when-stack-never-releases
       (if-not (gc-available?)
         (is true "skipped: --expose-gc required")
         (let [disposed (atom 0)]
           ;; tracked at module scope: the stack arm lands in the unbound
           ;; global context that nobody releases, so only the GC path fires.
           (register-combined-gc-path! disposed)
           (await (drain-gc! 12 (fn [] (pos? @disposed))))
           (is (= 1 @disposed)
               "combined item with no stack release disposes via the GC path"))))

     (deftest ^:async cljs-combined-no-double-fire-after-stack-then-gc
       (if-not (gc-available?)
         (is true "skipped: --expose-gc required")
         (let [disposed (atom 0)]
           (.releasing_fn resource
                          (fn [] (.gc_track resource #js {:id "dual"} (fn [] (swap! disposed inc)))))
           (is (= 1 @disposed) "stack release fired the disposer once")
           ;; The token was unregistered on stack release, so a later GC
           ;; must not re-enter wrapped.
           (await (drain-gc! 6 (fn [] false)))
           (is (= 1 @disposed)
               "GC after stack release does not double-fire (token unregistered)"))))

     ;; chain-resources real-GC pinning (the older resource stays alive until
     ;; the newer is collected) is not deterministically testable under V8 GC
     ;; without flaky multi-cycle assertions, so it is left to the :clj
     ;; gc-resources leg; here only the pass-through contract is asserted.
     (deftest cljs-chain-resources-returns-new-resource
       (cleanup!)
       (let [old-res #js {:id "parent"}
             new-res #js {:id "child"}
             ret (.chain_resources resource new-res old-res)]
         (is (identical? new-res ret) "chain-resources returns the newer resource")))

     (deftest cljs-nil-pred-and-falsy-items-release
       (cleanup!)
       (let [fired (atom 0)
             ctx (.make_closeable_context
                  resource
                  (fn []
                    (.stack_track resource false (fn [] (swap! fired inc)))
                    (.stack_track resource nil (fn [] (swap! fired inc)))
                    (.stack_track resource js/undefined (fn [] (swap! fired inc)))
                    nil))]
         (.stack_release_resource_seq resource @(.-entries ctx) :pred nil)
         (is (= 3 @fired)
             "stack-release-resource-seq with :pred nil releases false, null, and undefined"))
       (let [fired (atom 0)]
         (.stack_track resource false (fn [] (swap! fired inc)))
         (.stack_release_current_resources resource nil)
         (is (= 1 @fired)
             "stack-release-current-resources with nil pred releases tracked resources")))

     (deftest cljs-unstringifiable-disposer-preserves-error-and-restores-context
       (cleanup!)
       (let [orig (.-warn js/console)
             earlier (atom [])
             null-proto (js/Object.create nil)
             bad-to-string #js {:toString (fn [] (throw (js/Error. "toString-boom")))}]
         (aset null-proto (.-dispose js/Symbol)
               (fn [] (throw (js/Error. "dispose-boom"))))
         (aset bad-to-string (.-dispose js/Symbol)
               (fn [] (throw (js/Error. "dispose-boom-2"))))
         (set! (.-warn js/console) (fn [& _]))
         (try
           (let [caught (try
                          (.releasing_fn
                           resource
                           (fn []
                             (.stack_track resource #js {:id "earlier"}
                                           (fn [] (swap! earlier conj "earlier")))
                             (.stack_track resource null-proto)
                             (.stack_track resource bad-to-string)
                             (.stack_track resource #js {:id "sym"}
                                           (fn [] (throw (js/Symbol "boom"))))
                             (throw (js/Error. "body-error"))))
                          nil
                          (catch :default e e))]
             (is (= "body-error" (some-> caught .-message))
                 "original body error is preserved when warning formatting fails")
             (is (= ["earlier"] @earlier)
                 "earlier disposer still runs after unstringifiable release failures")
             (is (false? (.in_stack_resource_context_QMARK_ resource))
                 "bound context flag is restored to false"))
           (finally
             (set! (.-warn js/console) orig)))))

     (deftest cljs-large-stack-context-releases-lifo
       (cleanup!)
       (let [n 50000
             count-atom (atom 0)
             first-released (atom nil)
             last-released (atom nil)]
         (.releasing_fn
          resource
          (fn []
            (dotimes [i n]
              (let [idx i]
                (.stack_track resource idx
                              (fn []
                                (when (nil? @first-released)
                                  (reset! first-released idx))
                                (reset! last-released idx)
                                (swap! count-atom inc)))))))
         (is (= n @count-atom) "all 50,000 items release without stack overflow")
         (is (= (dec n) @first-released) "most recent item releases first (LIFO)")
         (is (= 0 @last-released) "first tracked item releases last (LIFO)")))

     (deftest cljs-duplicate-stack-release-is-lifo
       (cleanup!)
       (let [order (atom [])
             item #js {:id "dup"}]
         (.stack_track resource item (fn [] (swap! order conj 1)))
         (.stack_track resource item (fn [] (swap! order conj 2)))
         (.stack_release resource item)
         (is (= [2 1] @order)
             "releasing duplicate tracks of the same item fires disposers LIFO")))

     ;; No test for overlapping concurrent contexts: that limitation is
     ;; documented on make-closeable-context (module-global *resource-context*,
     ;; no async-local isolation). Only the single-flight async path is tested.
     ))

;; Test runner: runs on module load (node --expose-gc resource_test.mjs).
;; run-tests returns a result map synchronously, or a Promise when any deftest
;; is ^:async; Promise.resolve normalises both. Exit non-zero on failure so
;; npm test surfaces regressions.
#?(:cljs
   (.then (js/Promise.resolve (t/run-tests))
          (fn [results]
            (let [fail (or (get results "fail") 0)
                  err  (or (get results "error") 0)]
              (when (pos? (+ fail err))
                (.exit js/process 1))))))
