module

public import SkewModel.Tree

@[expose] public section

namespace SkewModel

/-- `trees` pairs each tree with its size, as the Erlang term does. -/
structure SkewList (α : Type) where
  len : Nat
  trees : List (Nat × Tree α)

namespace Tree

/-- The tree has exactly the shape of a complete tree of size `w`. -/
def Shaped {α : Type} : Nat → Tree α → Prop
  | 1, leaf _ => True
  | w, node _ l r => w ≥ 3 ∧ w % 2 = 1 ∧ Shaped (w / 2) l ∧ Shaped (w / 2) r
  | _, _ => False

end Tree

namespace SkewList

def toList {α : Type} (s : SkewList α) : List α :=
  s.trees.flatMap (fun p => p.2.toList)

/-- V2: sizes strictly increase, except that the first two may be equal. -/
def Ascending : List Nat → Prop
  | [] => True
  | [_] => True
  | w1 :: w2 :: rest => w1 < w2 ∧ Ascending (w2 :: rest)

def SpineOk : List Nat → Prop
  | w1 :: w2 :: rest => w1 ≤ w2 ∧ Ascending (w2 :: rest)
  | _ => True

/-- V1-V3. -/
def Valid {α : Type} (s : SkewList α) : Prop :=
  (∀ p ∈ s.trees, p.2.Shaped p.1) ∧
  SpineOk (s.trees.map Prod.fst) ∧
  s.len = (s.trees.map Prod.fst).sum

end SkewList

end SkewModel
