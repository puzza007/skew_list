module

@[expose] public section

namespace SkewModel

/-- A complete binary tree with an element at every node, read in preorder. -/
inductive Tree (α : Type) where
  | leaf : α → Tree α
  | node : α → Tree α → Tree α → Tree α

namespace Tree

def toList {α : Type} : Tree α → List α
  | leaf x => [x]
  | node x l r => x :: (toList l ++ toList r)

end Tree

end SkewModel
