# Changelog

All notable changes to this project will be documented in this file.
The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [0.0.2] - 2026-12-01

### Changed
- squint-cljs is a peer dependency, `>=0.16.215`, with no upper limit. A
  later squint release does not need a new resource-tracker release.
- The build uses squint-cljs 0.16.215, an exact devDependency.
- The JVM parity tests use tech.resource 5.09 from Clojars. A local
  checkout of tech.resource is not necessary.

### Added
- CI runs the squint and JVM parity tests on each push. A weekly job runs
  the squint tests with the latest squint-cljs.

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
