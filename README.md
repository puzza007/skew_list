# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: in development, local only. Tier 1 is complete: `new/0`, `cons/2`,
> `hd/1`, `tl/1`, `length/1`, `nth/2`, `update/3`, `nthtail/2`, `to_list/1`,
> `from_list/1`, with 27 kernel-checked laws.

## Why

| Structure | Front `cons`/`tl` | Read/replace element N |
| :-- | :-- | :-- |
| Plain list | O(1) | O(N) |
| `array` | O(n): every index shifts | O(log n) |
| `queue` | O(1) amortised | O(n) |
| `skew_list` | O(1) worst case | O(log n) |

## API

| Function | Cost | Same result as |
| :-- | :-- | :-- |
| `new() -> S` | O(1) | `[]` |
| `cons(X, S) -> S` | O(1) | `[X \| L]` |
| `hd(S) -> X` | O(1) | `erlang:hd/1` |
| `tl(S) -> S` | O(1) | `erlang:tl/1` |
| `length(S) -> N` | O(1) | `erlang:length/1` |
| `nth(N, S) -> X` | O(log n) | `lists:nth/2` |
| `update(N, X, S) -> S` | O(log n) | position `N` replaced; raises as `lists:nth/2` |
| `nthtail(N, S) -> S` | O(log n) | `lists:nthtail/2` |
| `to_list(S) -> L` | O(n) | the elements in order |
| `from_list(L) -> S` | O(length(L)) | the elements of `L`; `badarg` as `erlang:length/1` |

Two skew lists are `=:=` exactly when their elements are, position by
position: every length has exactly one shape.

## What is proven

Filled in from the release's `verification_report.json`: the commit, the
OTP, Elixir, Lynx and Lean versions, and the `.beam` MD5.

Trusted rather than proven: Lynx's translator and its model of the Erlang
runtime, the Erlang compiler back end, the Erlang runtime system, Lean's
kernel, and the reference functions `elements/1` and `ref_update/3`.
Exception values match `lists` on the pinned OTP release. On other
releases the library is covered by EUnit and PropEr tests.

## License

MIT
