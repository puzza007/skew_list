# skew_list

An Erlang implementation of Chris Okasaki's skew binary random-access list:
a persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. Every exported function has laws comparing it with
the equivalent plain-list operation, and those laws are proved in Lean 4
with [Lynx](https://github.com/josevalim/lynx).

> Status: 0.4.0, developed locally and not published. Tier 1 (`new/0`,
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
| `skew_list.beam` MD5 (`beam_lib:md5/1`) | `32559f56df5708aa3d18a41d970997f5` |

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
`n` integers, on OTP 29.1.3 (Apple silicon), best of three runs. `skew_list_bench:run()`
reproduces the table.

| n | nth list | nth array | nth skew | update list | update array | update skew | cons+tl list | cons+tl queue | cons+tl skew | words list | words array | words skew |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 16 | 14 ns | 9 ns | 19 ns | 80 ns | 68 ns | 31 ns | 2 ns | 4 ns | 6 ns | 32 | 44 | 42 |
| 256 | 93 ns | 10 ns | 31 ns | 1.1 µs | 48 ns | 93 ns | 2 ns | 4 ns | 5 ns | 512 | 316 | 522 |
| 4096 | 1.6 µs | 13 ns | 30 ns | 17.8 µs | 31 ns | 41 ns | 2 ns | 4 ns | 6 ns | 8192 | 4668 | 8202 |
| 65536 | 15.5 µs | 11 ns | 36 ns | 362.3 µs | 40 ns | 44 ns | 3 ns | 6 ns | 6 ns | 131072 | 74300 | 131082 |
| 1000000 | 282.2 µs | 17 ns | 46 ns | 13.1 ms | 85 ns | 102 ns | 4 ns | 6 ns | 8 ns | 2000000 | 1133400 | 2000028 |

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
| 16 | 26 ns | 69 ns | 28 ns | 57 ns | 41 ns | 139 ns | 73 ns | 100 ns | 99 ns | 215 ns | 66 ns | 107 ns |
| 256 | 449 ns | 1.2 µs | 399 ns | 1.8 µs | 644 ns | 3.5 µs | 1.2 µs | 2.2 µs | 1.8 µs | 2.7 µs | 1.5 µs | 2.6 µs |
| 4096 | 7.6 µs | 19.3 µs | 6.6 µs | 35.6 µs | 11.3 µs | 101.9 µs | 35.5 µs | 70.0 µs | 73.1 µs | 86.1 µs | 55.6 µs | 87.5 µs |
| 65536 | 131.9 µs | 370.2 µs | 129.8 µs | 697.3 µs | 243.4 µs | 2.4 ms | 619.0 µs | 774.6 µs | 1.3 ms | 1.2 ms | 685.4 µs | 1.2 ms |
| 1000000 | 2.3 ms | 6.5 ms | 1.8 ms | 8.8 ms | 5.6 ms | 49.4 ms | 13.3 ms | 23.3 ms | 30.2 ms | 30.6 ms | 25.7 ms | 33.3 ms |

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
| 16 | 10 ns | 6 ns | 22 ns | 72 ns | 19 ns | 56 ns | 18 ns | 18 ns | 10 ns | 26 ns | 32 | 26 |
| 256 | 319 ns | 9 ns | 113 ns | 112 ns | 431 ns | 980 ns | 408 ns | 31 ns | 217 ns | 344 ns | 512 | 42 |
| 4096 | 4.8 µs | 13 ns | 1.6 µs | 109 ns | 8.8 µs | 26.4 µs | 8.9 µs | 45 ns | 3.1 µs | 6.8 µs | 8192 | 58 |
| 65536 | 109.7 µs | 17 ns | 26.4 µs | 119 ns | 146.4 µs | 387.2 µs | 201.8 µs | 56 ns | 47.6 µs | 103.6 µs | 131072 | 74 |
| 1000000 | 645.8 µs | 42 ns | 462.0 µs | 117 ns | 3.2 ms | 11.2 ms | 2.3 ms | 200 ns | 470.9 µs | 1.6 ms | 2000000 | 420 |

* `last`, `sublist/3` from the middle and `duplicate` use the structure:
  O(log n) where `lists` is O(n), so thousands of times faster at 1,000,000.
  `duplicate` also takes 420 words for a million copies, against 2,000,000.
* `split` is about 2.5 to 3.5 times slower than `lists:split/2`: the suffix is
  O(log n), but the prefix has to be rebuilt in canonical shape, which costs
  more per element than a plain cons cell.
* `member` is two to three times slower than the `lists:member/2` BIF, which
  is written in C.

Tier 4, each next to the same operation on a plain list. `zip` pairs two
skew lists of `n` integers, `unzip` splits `n` pairs and `mapfoldl` maps and
sums. `skew_list_bench:run_tier4()` reproduces the table.

| n | zip list | zip skew | unzip list | unzip skew | mapfoldl list | mapfoldl skew |
| --: | --: | --: | --: | --: | --: | --: |
| 16 | 42 ns | 40 ns | 67 ns | 54 ns | 84 ns | 64 ns |
| 256 | 1.6 µs | 610 ns | 947 ns | 914 ns | 2.3 µs | 1.1 µs |
| 4096 | 26.9 µs | 20.3 µs | 26.1 µs | 18.5 µs | 36.7 µs | 15.8 µs |
| 65536 | 559.3 µs | 462.7 µs | 634.5 µs | 407.9 µs | 699.5 µs | 643.8 µs |
| 1000000 | 11.8 ms | 12.4 ms | 8.5 ms | 12.6 ms | 12.9 ms | 13.7 ms |

* `zip`, `unzip` and `mapfoldl` keep the tree shapes and run within about 1.5
  times of `lists` either way; they are there for convenience, not speed.

## License

MIT
