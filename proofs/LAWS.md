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
