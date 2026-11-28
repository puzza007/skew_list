# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: 0.1.0, developed locally and not published. Tier 1 is complete:
> `new/0`, `cons/2`, `hd/1`, `tl/1`, `length/1`, `nth/2`, `update/3`,
> `nthtail/2`, `to_list/1`, `from_list/1`, with 27 kernel-checked laws.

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

Every export has laws stating that it agrees with the plain-list operation
on its elements (see [proofs/LAWS.md](proofs/LAWS.md)). For 0.1.0 all 27
laws are kernel-checked by Lean through Lynx, on:

| Component | Version |
| :-- | :-- |
| Erlang/OTP | 27.3.4.20 (`compiler` 8.6.1.8) |
| Elixir | 1.18.6 |
| Lynx | `0126a980b13b80d962b20f07713b8c263e475017` |
| Lean | `leanprover/lean4:v4.36.0` |
| `skew_list.beam` MD5 (`beam_lib:md5/1`) | `3aa27e8969842f074d3cd771b7501f0e` |

`proofs/verify.exs` writes these values to
`proofs/_build/verification_report.json` on every run. Building with the
same OTP and `compiler` gives the same `.beam`, which you can compare by MD5.

Trusted rather than proven: Lynx's translator and its model of the Erlang
runtime, the Erlang compiler back end, the Erlang runtime system, Lean's
kernel, and the reference functions `elements/1` and `ref_update/3` in
`proofs/src/skew_list_laws.erl`.

Exception values match `lists` on the pinned OTP release; `hd/1`, `tl/1` and
`from_list/1` raise the BIFs' own `badarg` on every release. On other OTP
releases the library is covered by EUnit and PropEr tests, not proofs.

## Benchmarks

Nanoseconds per operation (best of three) and memory in words for a list of
`n` integers, on OTP 27.3.4.20 (Apple silicon). `skew_list_bench:run()`
reproduces the table.

| n | nth list | nth array | nth skew | update list | update array | update skew | cons+tl list | cons+tl queue | cons+tl skew | words list | words array | words skew |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 16 ns | 11 ns | 20 ns | 126 ns | 37 ns | 31 ns | 2 ns | 4 ns | 6 ns | 32 | 40 | 42 |
| 64 | 34 ns | 9 ns | 27 ns | 301 ns | 57 ns | 68 ns | 2 ns | 4 ns | 5 ns | 128 | 95 | 138 |
| 256 | 104 ns | 10 ns | 32 ns | 1.1 µs | 43 ns | 38 ns | 2 ns | 4 ns | 5 ns | 512 | 340 | 522 |
| 1024 | 384 ns | 12 ns | 32 ns | 4.4 µs | 40 ns | 38 ns | 2 ns | 5 ns | 6 ns | 2048 | 1307 | 2058 |
| 4096 | 1.9 µs | 14 ns | 31 ns | 18.6 µs | 44 ns | 44 ns | 2 ns | 6 ns | 7 ns | 8192 | 5080 | 8202 |
| 16384 | 4.7 µs | 20 ns | 36 ns | 97.8 µs | 111 ns | 89 ns | 3 ns | 8 ns | 11 ns | 32768 | 20243 | 32778 |
| 65536 | 41.9 µs | 43 ns | 61 ns | 411.3 µs | 88 ns | 76 ns | 4 ns | 6 ns | 7 ns | 131072 | 80860 | 131082 |
| 1000000 | 303.6 µs | 19 ns | 50 ns | 4.5 ms | 85 ns | 67 ns | 2 ns | 6 ns | 8 ns | 2000000 | 1233338 | 2000028 |

* `nth/2` beats `lists:nth/2` from about n = 64 and `update/3` beats
  rebuilding a plain list from n = 16.
* `array` is about twice as fast for `nth` but has no cheap front insert.
* `cons` + `tl` costs about three times a plain list cons cell, because each
  call allocates the `{skew_list, Len, Trees}` wrapper; it is close to
  `queue`.
* Memory is the same as a plain list (2 words per element) plus about 10
  words.

## License

MIT
