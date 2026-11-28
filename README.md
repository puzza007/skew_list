# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: 0.3.0, developed locally and not published. Tier 1 (`new/0`,
> `cons/2`, `hd/1`, `tl/1`, `length/1`, `nth/2`, `update/3`, `nthtail/2`,
> `to_list/1`, `from_list/1`), Tier 2 (`foldl/3`, `foldr/3`, `map/2`,
> `filter/2`, `append/2`, `reverse/1`) and Tier 3 (`last/1`, `member/2`,
> `all/2`, `any/2`, `sublist/2,3`, `split/2`, `duplicate/2`) are complete,
> with 61 kernel-checked laws.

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
| `foldl(F, Acc, S) -> Acc` | O(n) | `lists:foldl/3` |
| `foldr(F, Acc, S) -> Acc` | O(n) | `lists:foldr/3` |
| `map(F, S) -> S` | O(n) | `lists:map/2`; keeps the tree shapes |
| `filter(Pred, S) -> S` | O(n) | `lists:filter/2`; `{bad_filter, V}` for a non-boolean |
| `append(S1, S2) -> S` | O(length(S1)) | `lists:append/2` |
| `reverse(S) -> S` | O(n) | `lists:reverse/1` |
| `last(S) -> X` | O(log n) | `lists:last/1` |
| `member(X, S) -> boolean()` | O(n), stops at the first match | `lists:member/2` |
| `all(Pred, S)`, `any(Pred, S)` | O(n), stop at the first decisive element | `lists:all/2`, `lists:any/2` |
| `sublist(S, Len)`, `sublist(S, Start, Len)` | O(Len + log n) | `lists:sublist/2,3` |
| `split(N, S) -> {S1, S2}` | O(N + log n) | `lists:split/2` |
| `duplicate(N, X) -> S` | O(log n) time and memory (shared subtrees) | `lists:duplicate/2` |

The functions that take a fun raise `function_clause` when it is not a fun of
the right arity, even for an empty list, and pass through anything the fun
raises, as `lists` does.

Two skew lists are `=:=` exactly when their elements are, position by
position: every length has exactly one shape.

## What is proven

Every export has laws stating that it agrees with the plain-list operation
on its elements (see [proofs/LAWS.md](proofs/LAWS.md)). All 61 laws are
kernel-checked by Lean through Lynx, on:

| Component | Version |
| :-- | :-- |
| Erlang/OTP | 29.1.3 (`compiler` 10.0.8) |
| Elixir | 1.20.5 |
| Lynx | `0126a980b13b80d962b20f07713b8c263e475017` |
| Lean | `leanprover/lean4:v4.36.0` |
| `skew_list.beam` MD5 (`beam_lib:md5/1`) | `753e6b2f5fbcf05242eb5f96cf956337` |

`proofs/verify.exs` writes these values to
`proofs/_build/verification_report.json` on every run. Building with the
same OTP and `compiler` gives the same `.beam`, which you can compare by MD5.

### Functions that take a fun

`foldl/3`, `foldr/3`, `map/2`, `filter/2`, `all/2` and `any/2` call code
the library does not control, so what is proved depends on the fun:

| Guarantee | Condition on `F` | Claim | Checked against the compiled code |
| :-- | :-- | :-- | :-- |
| Result | deterministic | the result, or the exception, equals that of the `lists` function | Yes: a Lean lemma (`*_agrees`) stated for every Lynx dispatcher |
| Order | none | `F` is called with the same arguments, in the same order, as by `lists` | No: proved in the Lean model, and tested by recording every call |

*Deterministic* means the fun's result or exception depends only on its
arguments (including the accumulator for the folds). Throwing to exit early,
closures over captured values and calls to other deterministic funs all
qualify. Funs that use the process dictionary, ETS, `self()`, time, `rand` or
I/O do not: for them only the Order guarantee applies, and it is not
kernel-checked against the compiled code. The call order is that of `lists`
on OTP 29.1.3 (`map/2`, `filter/2`, `all/2` and `any/2` call first to
last, `foldr/3` last to first; `all/2` and `any/2` stop at the first decisive
result); it is identical on OTP 27 and 28.

The Erlang laws themselves range over eight pure sample funs in
`skew_list_laws:samples/0`, which is what keeps them from being vacuous.

### Trusted

Trusted rather than proven: Lynx's translator and its model of the Erlang
runtime, including its hand-written models of `lists:reverse/2`, `lists:member/2`
and `++`;
the Erlang compiler back end; the Erlang runtime system; Lean's kernel; the
reference functions `elements/1` and `ref_update/3` in
`proofs/src/skew_list_laws.erl`; that a caller's deterministic fun behaves
like some Lynx dispatcher's `pure`; and that the translation of the compiled
module describes how it runs inside the caller's program.

Exception values match `lists` on the pinned OTP release; `hd/1`, `tl/1` and
`from_list/1` raise the BIFs' own `badarg` on every release. On other OTP
releases the library is covered by EUnit and PropEr tests, not proofs. The
laws were also checked, unchanged, on OTP 27.3.4.20 (the 0.2.0 pin) and
28.5.0.5.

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

Tier 2, each next to the route through `lists` (`to_list/1`, the `lists`
function, then `from_list/1` when the result is a skew list); `append` adds
16 elements. `skew_list_bench:run_tier2()` reproduces the table.

| n | foldl skew | foldl via lists | foldr skew | foldr via lists | map skew | map via lists | filter skew | filter via lists | append skew | append via lists | reverse skew | reverse via lists |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 32 ns | 69 ns | 63 ns | 57 ns | 38 ns | 156 ns | 80 ns | 113 ns | 124 ns | 276 ns | 105 ns | 163 ns |
| 256 | 499 ns | 887 ns | 426 ns | 1.8 µs | 714 ns | 4.4 µs | 1.5 µs | 3.0 µs | 2.7 µs | 4.0 µs | 2.2 µs | 2.9 µs |
| 4096 | 8.1 µs | 34.4 µs | 8.7 µs | 50.4 µs | 12.4 µs | 133.6 µs | 49.2 µs | 91.8 µs | 112.5 µs | 136.5 µs | 76.4 µs | 112.7 µs |
| 65536 | 129.4 µs | 342.4 µs | 122.7 µs | 613.9 µs | 239.9 µs | 2.0 ms | 689.8 µs | 1.2 ms | 1.7 ms | 1.9 ms | 1.3 ms | 1.8 ms |
| 1000000 | 2.3 ms | 5.9 ms | 1.7 ms | 9.8 ms | 6.2 ms | 38.4 ms | 18.0 ms | 20.4 ms | 35.0 ms | 35.8 ms | 25.5 ms | 42.1 ms |

* `foldl`, `foldr` and `map` walk the trees directly and are 2 to 8 times
  faster than converting; `map` gains most because it keeps the shapes.
* `filter`, `append` and `reverse` build a temporary plain list, as the
  route through `lists` does, and are close to it.

Tier 3, each next to the same operation on a plain list, on OTP 29.1.3.
`sublist` takes 16 elements from the middle, `split` cuts in half, and
`member` searches for a missing element. Memory is for `duplicate(n, x)`.
`skew_list_bench:run_tier3()` reproduces the table.

| n | last list | last skew | sublist list | sublist skew | split list | split skew | duplicate list | duplicate skew | member list | member skew | words duplicate list | words duplicate skew |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 11 ns | 6 ns | 22 ns | 71 ns | 18 ns | 70 ns | 21 ns | 19 ns | 12 ns | 25 ns | 32 | 26 |
| 256 | 351 ns | 10 ns | 249 ns | 174 ns | 469 ns | 1.1 µs | 427 ns | 32 ns | 332 ns | 432 ns | 512 | 42 |
| 4096 | 4.7 µs | 16 ns | 1.6 µs | 121 ns | 8.6 µs | 32.9 µs | 8.8 µs | 48 ns | 3.4 µs | 6.9 µs | 8192 | 58 |
| 65536 | 49.4 µs | 17 ns | 26.2 µs | 242 ns | 145.8 µs | 611.1 µs | 243.8 µs | 115 ns | 50.9 µs | 95.2 µs | 131072 | 74 |
| 1000000 | 732.4 µs | 33 ns | 686.0 µs | 275 ns | 3.6 ms | 11.8 ms | 2.6 ms | 367 ns | 419.5 µs | 1.5 ms | 2000000 | 420 |

* `last`, `sublist/3` from the middle and `duplicate` use the structure:
  O(log n) where `lists` is O(n), so thousands of times faster at 1,000,000.
  `duplicate` also takes 420 words for a million copies, against 2,000,000.
* `split` is about three times slower than `lists:split/2`: the suffix is
  O(log n), but the prefix is rebuilt with `cons`, which costs more per
  element than a plain cons cell.
* `member` is about twice as slow as the `lists:member/2` BIF, which is
  written in C.

## License

MIT
