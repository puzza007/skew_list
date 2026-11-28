module

public import SkewModel.Valid

@[expose] public section

namespace SkewModel

namespace SkewList

/-! ## `reverse` and `append`

Both are built from Tier 1 operations: `reverse` is `fromList` of the reversed
elements, and `append` conses the first list's elements onto the second. -/

/-- Consing elements one by one onto `s`, as `skew_list:from_list_rev/2`. -/
def consAll {α : Type} (xs : List α) (s : SkewList α) : SkewList α :=
  xs.foldl (fun acc x => cons x acc) s

theorem consAll_eq_foldr {α : Type} (xs : List α) (s : SkewList α) :
    consAll xs.reverse s = xs.foldr cons s := by
  simp [consAll, List.foldl_reverse]

theorem foldr_cons_valid {α : Type} (xs : List α) {s : SkewList α} (h : s.Valid) :
    (xs.foldr cons s).Valid := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact cons_valid x ih

theorem foldr_cons_toList {α : Type} (xs : List α) (s : SkewList α) :
    (xs.foldr cons s).toList = xs ++ s.toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cons_correct, ih]

theorem reverse_spec {α : Type} (s : SkewList α) :
    (fromList s.toList.reverse).Valid ∧ (fromList s.toList.reverse).toList = s.toList.reverse :=
  ⟨fromList_valid _, fromList_correct _⟩

theorem append_spec {α : Type} (s1 : SkewList α) {s2 : SkewList α} (h : s2.Valid) :
    (s1.toList.foldr cons s2).Valid ∧ (s1.toList.foldr cons s2).toList = s1.toList ++ s2.toList :=
  ⟨foldr_cons_valid _ h, foldr_cons_toList _ _⟩

end SkewList

end SkewModel
