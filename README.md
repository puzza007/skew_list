# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: 0.5.0, developed locally and not published. Tier 1 (`new/0`,
> `cons/2`, `hd/1`, `tl/1`, `length/1`, `nth/2`, `update/3`, `nthtail/2`,
> `to_list/1`, `from_list/1`), Tier 2 (`foldl/3`, `foldr/3`, `map/2`,
> `filter/2`, `append/2`, `reverse/1`) and Tier 3 (`last/1`, `member/2`,
> `all/2`, `any/2`, `sublist/2,3`, `split/2`, `duplicate/2`) and Tier 4
> (`zip/2`, `unzip/1`, `mapfoldl/3`, `mapfoldr/3`) are complete, with 73
> kernel-checked laws.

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
| `zip(S1, S2) -> S` | O(n), trees paired directly | `lists:zip/2`; `function_clause` for unequal lengths |
| `unzip(S) -> {S1, S2}` | O(n) | `lists:unzip/1`; `function_clause` for a non-pair |
| `mapfoldl(F, Acc, S)`, `mapfoldr(F, Acc, S)` | O(n) | `lists:mapfoldl/3`, `lists:mapfoldr/3`; `{badmatch, V}` for a non-pair result |

The functions that take a fun raise `function_clause` when it is not a fun of
the right arity, even for an empty list, and pass through anything the fun
raises, as `lists` does.

Two skew lists are `=:=` exactly when their elements are, position by
position: every length has exactly one shape.

## What is proven

Every export has laws stating that it agrees with the plain-list operation
on its elements (see [proofs/LAWS.md](proofs/LAWS.md)). All 73 laws are
kernel-checked by Lean through Lynx, on:

| Component | Version |
| :-- | :-- |
| Erlang/OTP | 29.1.3 (`compiler` 10.0.8) |
| Elixir | 1.20.5 |
| Lynx | `0126a980b13b80d962b20f07713b8c263e475017` |
| Lean | `leanprover/lean4:v4.36.0` |
| `skew_list.beam` MD5 (`beam_lib:md5/1`) | `6a761aaf2d4f962af6b5df765f86dbbe` |

`proofs/verify.exs` writes these values to
`proofs/_build/verification_report.json` on every run. Building with the
same OTP and `compiler` gives the same `.beam`, which you can compare by MD5.

### Functions that take a fun

`foldl/3`, `foldr/3`, `map/2`, `filter/2`, `all/2`, `any/2`, `mapfoldl/3`
and `mapfoldr/3` call code the library does not control, so what is proved
depends on the fun:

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
on OTP 29.1.3 (`map/2`, `filter/2`, `all/2`, `any/2` and `mapfoldl/3` call
first to last, `foldr/3` and `mapfoldr/3` last to first; `all/2` and `any/2` stop at the first decisive
result); it is identical on OTP 27 and 28.

The Erlang laws themselves range over nine pure sample funs in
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
`n` integers, on OTP 29.1.3 on an Intel Core i9-14900KF running Linux, pinned
to its performance cores. The `.beam` is the one the proofs verify (same MD5).
`skew_list_bench:run()` reproduces the table.

| n | nth list | nth array | nth skew | update list | update array | update skew | cons+tl list | cons+tl queue | cons+tl skew | words list | words array | words skew |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 22 ns | 9 ns | 26 ns | 143 ns | 88 ns | 73 ns | 6 ns | 17 ns | 18 ns | 32 | 44 | 42 |
| 256 | 131 ns | 11 ns | 50 ns | 1.8 µs | 68 ns | 125 ns | 6 ns | 17 ns | 17 ns | 512 | 316 | 522 |
| 4096 | 2.5 µs | 14 ns | 66 ns | 21.9 µs | 59 ns | 92 ns | 6 ns | 17 ns | 18 ns | 8192 | 4668 | 8202 |
| 65536 | 45.7 µs | 18 ns | 53 ns | 364.8 µs | 70 ns | 99 ns | 6 ns | 19 ns | 17 ns | 131072 | 74300 | 131082 |
| 1000000 | 499.6 µs | 30 ns | 81 ns | 8.3 ms | 94 ns | 112 ns | 7 ns | 18 ns | 17 ns | 2000000 | 1133400 | 2000028 |

* `nth/2` beats `lists:nth/2` from about n = 64, and `update/3` beats
  rebuilding a plain list from n = 16.
* `array` is about 3 to 5 times faster for `nth` but has no cheap front insert.
* `cons` + `tl` costs about three times a plain list cons cell, because each
  call allocates the `{skew_list, Len, Trees}` wrapper; it matches `queue`.
* Memory is the same as a plain list (2 words per element) plus about 10
  words.

Tier 2, each next to the route through `lists` (`to_list/1`, the `lists`
function, then `from_list/1` when the result is a skew list); `append` adds
16 elements at the end and `prepend` puts 16 in front (`append(T, S)`).
`skew_list_bench:run_tier2()` reproduces the table.

| n | foldl skew | foldl via lists | foldr skew | foldr via lists | map skew | map via lists | filter skew | filter via lists | append skew | append via lists | prepend skew | prepend via lists | reverse skew | reverse via lists |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 68 ns | 128 ns | 82 ns | 124 ns | 94 ns | 218 ns | 163 ns | 192 ns | 259 ns | 286 ns | 254 ns | 287 ns | 139 ns | 170 ns |
| 256 | 964 ns | 2.0 µs | 1.3 µs | 2.2 µs | 1.4 µs | 3.2 µs | 2.2 µs | 2.6 µs | 2.1 µs | 2.7 µs | 347 ns | 2.3 µs | 1.9 µs | 2.5 µs |
| 4096 | 14.7 µs | 49.8 µs | 20.7 µs | 40.1 µs | 22.1 µs | 79.9 µs | 35.2 µs | 50.0 µs | 85.9 µs | 46.1 µs | 345 ns | 61.4 µs | 55.3 µs | 46.0 µs |
| 65536 | 243.3 µs | 561.4 µs | 332.2 µs | 685.7 µs | 390.2 µs | 859.2 µs | 596.5 µs | 722.5 µs | 755.9 µs | 811.5 µs | 342 ns | 826.3 µs | 694.8 µs | 855.7 µs |
| 1000000 | 3.8 ms | 9.8 ms | 5.2 ms | 10.1 ms | 10.5 ms | 19.9 ms | 10.4 ms | 15.4 ms | 10.7 ms | 19.0 ms | 367 ns | 16.7 ms | 10.6 ms | 18.2 ms |

* `foldl`, `foldr` and `map` walk the trees directly and are 1.4 to 3 times
  faster than converting; `map` gains most because it keeps the shapes.
* `filter`, `append` and `reverse` rebuild in one pass and are usually faster
  than the route through `lists`, by up to about 1.8 times. At some sizes they
  are up to 1.5 times slower instead (`append` at 4096 in an earlier run): the
  cost moves with where garbage collections fall, and the same size flips the
  other way with a larger initial heap (`+hms`).
* `append` rebuilds while the second list is no longer than the first, and
  otherwise conses the first list's elements onto the second. Either way it is
  O(length(S1)), so `prepend` takes the same 350 ns or so at every size.

Tier 3, each next to the same operation on a plain list. `sublist` takes 16
elements from the middle, `split` cuts in half, and `member` searches for a
missing element. Memory is for `duplicate(n, x)`.
`skew_list_bench:run_tier3()` reproduces the table.

| n | last list | last skew | sublist list | sublist skew | split list | split skew | duplicate list | duplicate skew | member list | member skew | words duplicate list | words duplicate skew |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 21 ns | 11 ns | 35 ns | 139 ns | 44 ns | 106 ns | 61 ns | 41 ns | 10 ns | 55 ns | 32 | 26 |
| 256 | 511 ns | 15 ns | 207 ns | 181 ns | 596 ns | 716 ns | 895 ns | 60 ns | 235 ns | 709 ns | 512 | 42 |
| 4096 | 9.4 µs | 22 ns | 2.1 µs | 194 ns | 12.1 µs | 12.2 µs | 14.6 µs | 85 ns | 3.7 µs | 11.4 µs | 8192 | 58 |
| 65536 | 129.7 µs | 29 ns | 32.3 µs | 206 ns | 181.9 µs | 217.4 µs | 299.1 µs | 105 ns | 58.3 µs | 186.7 µs | 131072 | 74 |
| 1000000 | 2.0 ms | 57 ns | 502.2 µs | 236 ns | 4.3 ms | 4.5 ms | 4.4 ms | 291 ns | 912.5 µs | 3.0 ms | 2000000 | 420 |

* `last`, `sublist/3` from the middle and `duplicate` use the structure:
  O(log n) where `lists` is O(n), so thousands of times faster at 1,000,000.
  `duplicate` also takes 420 words for a million copies, against 2,000,000.
* From a few hundred elements, `split` is within about 1.2 times of
  `lists:split/2`, and level with it at 1,000,000: the suffix is O(log n), and
  the prefix is rebuilt in one pass. On very short lists the rebuild's fixed
  cost makes it about 2.5 times slower.
* `member` is about three times slower than the `lists:member/2` BIF, which
  is written in C.

Tier 4, each next to the same operation on a plain list. `zip` pairs two
skew lists of `n` integers, `unzip` splits `n` pairs and `mapfoldl` maps and
sums. `skew_list_bench:run_tier4()` reproduces the table.

| n | zip list | zip skew | unzip list | unzip skew | mapfoldl list | mapfoldl skew |
| --: | --: | --: | --: | --: | --: | --: |
| 16 | 104 ns | 121 ns | 96 ns | 159 ns | 142 ns | 173 ns |
| 256 | 1.6 µs | 1.6 µs | 1.6 µs | 2.4 µs | 2.1 µs | 2.2 µs |
| 4096 | 25.6 µs | 24.8 µs | 24.1 µs | 38.8 µs | 34.2 µs | 36.5 µs |
| 65536 | 431.4 µs | 423.4 µs | 455.6 µs | 659.5 µs | 572.6 µs | 595.5 µs |
| 1000000 | 17.5 ms | 6.3 ms | 10.9 ms | 15.9 ms | 12.7 ms | 11.9 ms |

* `zip`, `unzip` and `mapfoldl` keep the tree shapes and run within about 1.7
  times of `lists` either way (`unzip` is the slowest); they are there for
  convenience, not speed. At 1,000,000, `zip` is about 2.8 times faster.

## License

MIT
