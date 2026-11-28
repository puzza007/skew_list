module

public import SkewModel.Valid

@[expose] public section

namespace SkewModel

/-! ## Tier 3 model facts -/

namespace Tree

/-- The rightmost leaf, as `skew_list:last_tree/2` finds it. -/
def lastElem {α : Type} : Tree α → α
  | .leaf x => x
  | .node _ _ r => r.lastElem

theorem toList_getLast? {α : Type} : ∀ (t : Tree α), t.toList.getLast? = some t.lastElem
  | .leaf x => rfl
  | .node x l r => by
    simp only [toList, lastElem, List.getLast?_cons, List.getLast?_append, toList_getLast? r]
    rfl

end Tree

namespace SkewList

theorem toList_getLast? {α : Type} (s : SkewList α) :
    s.toList.getLast? = (s.trees.getLast?).map (fun p => p.2.lastElem) := by
  rcases s with ⟨n, ts⟩
  simp only [toList]
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_cons]
    cases rest with
    | nil => simp [Tree.toList_getLast?]
    | cons q rest' => simp [List.getLast?_cons]

end SkewList

end SkewModel
