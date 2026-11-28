# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: in development. Only `new/0` is exported so far.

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
