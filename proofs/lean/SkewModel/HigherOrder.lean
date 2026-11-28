module

public import SkewModel.Valid

@[expose] public section

namespace SkewModel

/-! ## Monad-generic models of the higher-order functions

Each model calls its fun argument explicitly, in `lists`' order. The Order
theorems state that each model equals the matching Lean `List` operation in
every lawful monad. -/

namespace Tree

/-- Root, then left, then right, as `skew_list:foldl_tree/4`. `f` takes the
element first and the accumulator second, like `lists:foldl/3`. -/
def foldlM {m : Type → Type} [Monad m] {α β : Type} (f : α → β → m β) : β → Tree α → m β
  | acc, .leaf x => f x acc
  | acc, .node x l r => do
    let a1 ← f x acc
    let a2 ← foldlM f a1 l
    foldlM f a2 r

theorem foldlM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β → m β) :
    ∀ (acc : β) (t : Tree α), t.foldlM f acc = t.toList.foldlM (fun a x => f x a) acc
  | acc, .leaf x => by simp [foldlM, toList]
  | acc, .node x l r => by
    simp only [foldlM, toList, List.foldlM_cons, List.foldlM_append]
    congr 1; funext a1
    rw [foldlM_order f a1 l]
    congr 1; funext a2
    exact foldlM_order f a2 r

/-- Right, then left, then root, as `skew_list:foldr_tree/4`. -/
def foldrM {m : Type → Type} [Monad m] {α β : Type} (f : α → β → m β) : β → Tree α → m β
  | acc, .leaf x => f x acc
  | acc, .node x l r => do
    let a1 ← foldrM f acc r
    let a2 ← foldrM f a1 l
    f x a2

theorem foldrM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β → m β) :
    ∀ (acc : β) (t : Tree α), t.foldrM f acc = t.toList.foldrM f acc
  | acc, .leaf x => by simp [foldrM, toList]
  | acc, .node x l r => by
    simp only [foldrM, toList, List.foldrM_cons, List.foldrM_append, bind_assoc, foldrM_order f acc r]
    congr 1; funext a1
    rw [foldrM_order f a1 l]

end Tree

namespace SkewList

def foldlM {m : Type → Type} [Monad m] {α β : Type} (f : α → β → m β) (acc : β) (s : SkewList α) : m β :=
  s.trees.foldlM (fun a p => p.2.foldlM f a) acc

theorem foldlM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β → m β)
    (acc : β) (s : SkewList α) : s.foldlM f acc = s.toList.foldlM (fun a x => f x a) acc := by
  rcases s with ⟨n, ts⟩
  simp only [foldlM, toList]
  induction ts generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldlM_cons, List.flatMap_cons, List.foldlM_append, Tree.foldlM_order]
    congr 1; funext a
    simpa only [Tree.foldlM_order] using ih a

def foldrM {m : Type → Type} [Monad m] {α β : Type} (f : α → β → m β) (acc : β) (s : SkewList α) : m β :=
  s.trees.foldrM (fun p a => p.2.foldrM f a) acc

theorem foldrM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β → m β)
    (acc : β) (s : SkewList α) : s.foldrM f acc = s.toList.foldrM f acc := by
  rcases s with ⟨n, ts⟩
  simp only [foldrM, toList]
  induction ts generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [Tree.foldrM_order] at ih
    simp only [List.foldrM_cons, List.flatMap_cons, List.foldrM_append, Tree.foldrM_order]
    rw [ih acc]

end SkewList

end SkewModel
