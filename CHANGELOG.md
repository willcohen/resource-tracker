# Changelog

All notable changes to this project will be documented in this file.
The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [0.0.2] - 2026-12-29

### Changed
- Move `squint-cljs` to `peerDependencies` (`>=0.16.215`, dev `0.16.220`). Upgrade `squint-cljs` from `0.14` or `0.15` first.
- Use `tech.resource 5.09` from Clojars for JVM parity tests.
- Use `prepack` instead of `prepare` and invoke local `squint` in npm scripts.

### Added
- Run Squint and JVM parity tests in CI on push.

### Fixed
- Release falsy tracked items (`false`, `null`, `undefined`) and treat a `nil` predicate as matching all resources, matching `tech.resource`.
- Guard release warning formatting and context restoration so unstringifiable items or errors do not leak remaining resources or leave `*bound-resource-context?*` stuck.
- Store stack context entries in a JS array so large contexts release in LIFO order without overflowing the call stack.

## [0.0.1] - 2026-07-08

First real release. Ports tech.resource to Squint as an ES module that works
end to end; the 0.0.1-alpha1 cherry build had several silently-broken paths
(gc registration was a no-op, dispose dispatch and stack-release fired on the
wrong value).

### Added
- stack + gc + combined first-wins tracking via `track`.
- `make-closeable-context` / `bind-and-execute` / `releasing-fn` for ES2023
  `using` and plain-JS callers; `Symbol.dispose` / `Symbol.asyncDispose` / `.close()` dispatch.
- cljc parity tests against tech.resource plus a `:cljs` `--expose-gc` suite.
- `LICENSE` (EPL-1.0), `prepublishOnly` build, `files` allow-list.

### Changed
- Compiler cherry-cljs -> squint-cljs.
- `stack-release` / `stack-ignore` match by `identical?`, not `=`.

## [0.0.1-alpha1] - 2024-12-12

Initial cherry-cljs pre-release. API shape only; several core paths did not work.
