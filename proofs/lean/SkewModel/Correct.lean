module

public import SkewModel.Ops
public import SkewModel.Oracles

@[expose] public section

namespace SkewModel

namespace SkewList

/-! ## Elements -/

theorem new_valid {α : Type} : (new : SkewList α).Valid := by
  simp [new, Valid, SpineOk]

theorem new_correct {α : Type} : (new : SkewList α).toList = [] := rfl

@[simp] theorem toList_mk {α : Type} (n : Nat) (ts : List (Nat × Tree α)) :
    (⟨n, ts⟩ : SkewList α).toList = ts.flatMap (fun p => p.2.toList) := rfl

theorem consTrees_toList {α : Type} (x : α) (ts : List (Nat × Tree α)) :
    (consTrees x ts).flatMap (fun p => p.2.toList) = x :: ts.flatMap (fun p => p.2.toList) := by
  unfold consTrees
  split
  · split <;> simp [Tree.toList]
  · simp [Tree.toList]

theorem cons_correct {α : Type} (x : α) (s : SkewList α) :
    (cons x s).toList = x :: s.toList := by
  simp [cons, toList, consTrees_toList]

theorem hd_correct {α : Type} (s : SkewList α) : s.hd = List.hdE s.toList := by
  rcases s with ⟨n, ts⟩
  cases ts with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨w, t⟩
    cases t <;> simp [hd, toList, Tree.toList, List.hdE]

theorem tlTrees_toList {α : Type} (ts : List (Nat × Tree α)) :
    (tlTrees ts).flatMap (fun p => p.2.toList) = (ts.flatMap (fun p => p.2.toList)).tail := by
  unfold tlTrees
  split <;> simp [Tree.toList]

theorem tl_correct {α : Type} (s : SkewList α) :
    s.tl.map toList = List.tlE s.toList := by
  rcases s with ⟨n, ts⟩
  cases ts with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨w, t⟩
    have h := tlTrees_toList ((w, t) :: rest)
    cases t <;> simp_all [tl, toList, Tree.toList, List.tlE, Except.map]

theorem fromList_correct {α : Type} (xs : List α) : (fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [fromList, List.foldr, cons_correct] at *; exact ih

theorem tl_cons {α : Type} (x : α) (s : SkewList α) : (cons x s).tl = .ok s := by
  rcases s with ⟨n, ts⟩
  match ts with
  | [] => rfl
  | [_] => rfl
  | (w1, t1) :: (w2, t2) :: rest =>
    by_cases h : w1 = w2
    · subst h
      simp [cons, consTrees, tl, tlTrees]
      omega
    · simp [cons, consTrees, tl, tlTrees, h]

end SkewList

end SkewModel
