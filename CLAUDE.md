# skew_list

Okasaki's skew binary random-access list for Erlang, with Lynx laws proved
in Lean. Design: `docs/designs/skew_list.md`; spike results:
`docs/designs/skew_list_spike.md`.

## Commands

- Everything: `scripts/check` (about 15 s; `--deep` adds 10,000 cases per
  property without cover; `CI=true` disables the proof cache).

Toolchain: `mise install` (versions in `.tool-versions`). Run every Erlang and
Elixir command as `scripts/pinned <cmd>` (`mise exec` alone loses to other
OTPs already on `PATH`, and rebar3 runs on the first `escript` it finds): a
build from another OTP leaves beams in `_build` that the pinned OTP cannot load
("corrupt atom table"). If that happens, delete the
affected `_build/*/plugins/<name>` or `_build/test/lib/<name>` and rebuild.

- Build: `rebar3 compile`
- Tests: `rebar3 do eunit --cover, proper --cover, cover --min_coverage=95`
- Lint: `rebar3 xref`, `rebar3 dialyzer`, `rebar3 fmt --check`
- Lean model: `cd proofs/lean && lake build`
- Proofs: `cd proofs && mix run verify.exs`

## Rules

- No export reaches `main` without verified laws (`verify.exs` checks coverage).
- No `lists` calls in `src/skew_list.erl`.
- Tree helpers always take the size `W` next to the tree.
- Higher-order code (Tier 2): bind every call to `F` to a variable before the
  next step, and never build a fun in `src/skew_list.erl`. The only funs the
  proofs program creates are in `skew_list_laws:samples/0`, and all are pure.
  Never add an effectful fun anywhere in the program: Lynx would translate
  every higher-order function at the `sequential` level and the refinement
  lemmas would stop type-checking.
- Never compile `src/skew_list.erl` from `proofs/`; `verify.exs` proves rebar3's `.beam`.
- Law names differ from predicate names (`<law>_ensures`, `<law>_requires`), and
  all `-law`/`-proof` attributes come before the first function.
- Law statements need a maintainer's approval in `proofs/LAWS.md`.
- Never write a literal `erlang:hd([])`; bind the empty list in the pattern
  (a literal call is a compiler warning, and warnings are errors).
