module

public import SkewModel.SkewList
public import SkewModel.Errors

@[expose] public section

namespace SkewModel

namespace SkewList

def new {α : Type} : SkewList α := ⟨0, []⟩

/-- Mirrors `skew_list:cons/2`: merge the first two trees when their sizes are equal. -/
def consTrees {α : Type} (x : α) : List (Nat × Tree α) → List (Nat × Tree α)
  | (w1, t1) :: (w2, t2) :: rest =>
    if w1 = w2 then (1 + w1 + w2, .node x t1 t2) :: rest
    else (1, .leaf x) :: (w1, t1) :: (w2, t2) :: rest
  | ts => (1, .leaf x) :: ts

def cons {α : Type} (x : α) (s : SkewList α) : SkewList α :=
  ⟨s.len + 1, consTrees x s.trees⟩

def hd {α : Type} (s : SkewList α) : Except SkewError α :=
  match s.trees with
  | [] => .error .badarg
  | (_, .leaf x) :: _ => .ok x
  | (_, .node x _ _) :: _ => .ok x

def tlTrees {α : Type} : List (Nat × Tree α) → List (Nat × Tree α)
  | [] => []
  | (_, .leaf _) :: rest => rest
  | (w, .node _ l r) :: rest => (w / 2, l) :: (w / 2, r) :: rest

def tl {α : Type} (s : SkewList α) : Except SkewError (SkewList α) :=
  match s.trees with
  | [] => .error .badarg
  | ts => .ok ⟨s.len - 1, tlTrees ts⟩

def fromList {α : Type} (xs : List α) : SkewList α :=
  xs.foldr cons new

end SkewList

end SkewModel
