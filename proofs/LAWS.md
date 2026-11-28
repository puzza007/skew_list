# skew_list law catalogue

Every export has the laws the Law catalogue rule in
[the design](../docs/designs/skew_list.md#law-catalogue-rule) requires. The
`@catalogue` map in `verify.exs` is the machine-checked copy of this table.
A maintainer approves each law statement before its proof is written.

`elements/1` is the trusted reference for "the elements of a skew list in
order". It lives in `src/skew_list_laws.erl` and is reviewed like
`ref_update/3`.

| Law | Statement | Uses | Phase | Approved | Status |
| :-- | :-- | :-- | :-- | :-- | :-- |
| `new_matches_list` | `elements(new()) =:= []` | `elements/1` | 1 | | verified |
| `new_preserves_valid` | `is_valid(new())` | `is_valid/1`, `SkewList.new_valid` | 1 | | verified |
| `cons_matches_list` | valid `S`: `elements(cons(X, S)) =:= [X \| elements(S)]` | `cons_refines`, `cons_correct` | 2 | | verified |
| `cons_preserves_valid` | valid `S`: `is_valid(cons(X, S))` | `cons_valid` | 2 | | verified |
| `hd_matches_erlang` | valid non-empty `S`: `hd(S) =:= erlang:hd(elements(S))` | `hd_refines`, `hd_correct`, `hd_link` | 2 | | verified |
| `hd_raises_like_erlang` | valid `S`: `hd(S)` and `erlang:hd(elements(S))` return or raise alike | as above | 2 | | verified |
| `tl_matches_erlang` | valid non-empty `S`: `elements(tl(S)) =:= erlang:tl(elements(S))` | `tl_refines`, `tl_correct`, `tl_link` | 2 | | verified |
| `tl_raises_like_erlang` | valid `S`: `tl(S)` and `erlang:tl(elements(S))` return or raise alike | as above | 2 | | verified |
| `tl_preserves_valid` | valid non-empty `S`: `is_valid(tl(S))` | `tl_valid` | 2 | | verified |
| `length_matches_erlang` | valid `S`: `length(S) =:= erlang:length(elements(S))` | `length_correct` | 2 | | verified |
| `to_list_matches_list` | valid `S`: `to_list(S) =:= elements(S)` | `to_list_refines` | 2 | | verified |
| `from_list_matches_list` | proper `L`: `elements(from_list(L)) =:= L` | `from_list_refines`, `fromList_correct` | 2 | | verified |
| `from_list_raises_like_erlang` | any `L`: `from_list(L)` and `erlang:length(L)` succeed or raise alike | `length_sound`, `length_error` | 2 | | verified |
| `from_list_preserves_valid` | proper `L`: `is_valid(from_list(L))` | `fromList_valid` | 2 | | verified |
| `equal_iff_elements_equal` | valid `S1`, `S2`: `(S1 =:= S2) =:= (elements(S1) =:= elements(S2))` | `canonical_unique`, `exactEq_encode` | 2 | | verified |
| `obs_hd_cons` | valid `S`: `hd(cons(X, S)) =:= X` | `cons_refines`, `hd_refines` | 2 | | verified |
| `obs_tl_cons` | valid `S`: `tl(cons(X, S)) =:= S` | `tl_cons` | 2 | | verified |
| `obs_length_cons` | valid `S`: `length(cons(X, S)) =:= length(S) + 1` | `cons_refines` | 2 | | verified |

Every law with a `valid S` precondition gets its model value from
`is_valid_sound` (`lynx_lean/LawHelpers.lean`): a term that `is_valid/1`
accepts is the encoding of a valid model value.
