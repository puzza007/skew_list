# skew_list proofs

Kernel-checked laws for `skew_list`, written in Erlang and proved in Lean 4
through [Lynx](https://github.com/josevalim/lynx). This project is never
published.

## Layout

| Path | Contents |
| :-- | :-- |
| `src/skew_list_laws.erl` | `-law`/`-proof` pairs, their predicates, and the trusted helpers `elements/1` and `is_valid/1` |
| `lean/SkewModel/` | Layer 1: the pure Lean model and its theorems (a standalone Lake package) |
| `lynx_lean/Encode.lean` | Layer 2 prelude: the encoding of model values as Erlang terms |
| `lynx_lean/OracleLinks.lean`, `BuildLinks.lean`, `Refinement.lean`, … | Layer 2 postludes: lemmas about the translated code |
| `verify.exs` | the only verification entry point |
| `LAWS.md` | the law catalogue |

## Running

Install the pinned toolchain from the repository root, then verify:

```sh
mise install            # Erlang, Elixir and rebar3 from ../.tool-versions
cd proofs/lean && lake build && cd ..
mix deps.get
mix run verify.exs
```

`verify.exs` refuses to run on an OTP or Elixir other than the one in
`.tool-versions`. `mix run verify.exs --allow-unpinned` runs anyway and marks
its report non-authoritative. Each run writes
`_build/verification_report.json`. When a module fails, its generated Lean
is in `debug/`.

`verify.exs` loads the Layer 1 files and `Encode.lean` as one prelude: a
generated header, then each file with its own `module`, `import` and
`@[expose] public section` lines blanked so diagnostics keep their line
numbers. Prelude files must use `@[expose] public section`, or `simp`
cannot unfold their definitions.

The `.beam` is compiled with `deterministic`, so Lynx diagnostics name the
`.beam` path rather than the source file.

## Rules

* Agents may write proofs. A maintainer approves every law statement in
  `LAWS.md` first.
* Law names differ from predicate names: `<law>_ensures`, `<law>_requires`.
* All `-law`/`-proof` attributes come before the first function.
* Law bodies use an inline `try` for exception comparisons. Since Tier 2,
  laws and the `<fn>_returns`/`<fn>_finishes` oracle helpers may call
  `lists` functions with the law's `F`, so those laws are at Lynx's `apply`
  level. No law creates a fun except `samples/0`, and every sample is pure.
* Results for callers' funs come from postlude lemmas stated for every
  `Lynx.Dispatcher` (`*_refines`, `*_link`, `*_agrees`), not from the laws,
  which cover only the sample funs.

## Bumping a pin

Change `.tool-versions`, `lean-toolchain` or the Lynx `ref` in a dedicated
PR, repair the refinement and oracle link lemmas, and update
`../test/skew_list_exceptions.eterm` if the new OTP raises different
exceptions. The CHANGELOG lists every exception value that changed.
