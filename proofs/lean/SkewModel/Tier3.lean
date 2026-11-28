module

public import SkewModel.Valid

@[expose] public section

namespace SkewModel

/-! ## Tier 3 model facts -/

theorem List.allM_append' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool) :
    ∀ (l1 l2 : List α), (l1 ++ l2).allM p = (do let b ← l1.allM p; if b then l2.allM p else pure false)
  | [], l2 => by simp [List.allM_nil]
  | x :: xs, l2 => by
    simp only [List.cons_append, List.allM_cons, bind_assoc]
    congr 1; funext b
    cases b
    · simp
    · simp [List.allM_append' p xs l2]

theorem List.anyM_append' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool) :
    ∀ (l1 l2 : List α), (l1 ++ l2).anyM p = (do let b ← l1.anyM p; if b then pure true else l2.anyM p)
  | [], l2 => by simp [List.anyM_nil]
  | x :: xs, l2 => by
    simp only [List.cons_append, List.anyM_cons, bind_assoc]
    congr 1; funext b
    cases b
    · simp [List.anyM_append' p xs l2]
    · simp

/-- One step of `skew_list:take_tree/4`: take `x` while elements remain to
be taken. -/
def takeStep {α : Type} (x : α) : Nat × List α → Nat × List α
  | (0, acc) => (0, acc)
  | (k + 1, acc) => (k, x :: acc)

theorem foldl_takeStep {α : Type} : ∀ (xs : List α) (k : Nat) (acc : List α),
    xs.foldl (fun st x => takeStep x st) (k, acc) = (k - min k xs.length, (xs.take k).reverse ++ acc)
  | [], k, acc => by simp
  | x :: xs, 0, acc => by
    rw [List.foldl_cons, show takeStep x (0, acc) = (0, acc) from rfl, foldl_takeStep xs 0 acc]
    simp
  | x :: xs, k + 1, acc => by
    rw [List.foldl_cons, show takeStep x (k + 1, acc) = (k, x :: acc) from rfl, foldl_takeStep xs k (x :: acc)]
    simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Prod.mk.injEq, and_true]
    omega

namespace Tree

/-- Root, then left, then right, stopping at the first `false`, as
`skew_list:all_tree/3`. -/
def allM {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool) : Tree α → m Bool
  | .leaf x => p x
  | .node x l r => do
    let b ← p x
    if b then do
      let b2 ← allM p l
      if b2 then allM p r else pure false
    else pure false

/-- Root, then left, then right, stopping at the first `true`. -/
def anyM {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool) : Tree α → m Bool
  | .leaf x => p x
  | .node x l r => do
    let b ← p x
    if b then pure true
    else do
      let b2 ← anyM p l
      if b2 then pure true else anyM p r

theorem allM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool) :
    ∀ (t : Tree α), t.allM p = t.toList.allM p
  | .leaf x => by
    have h : (fun b : Bool => if b = true then (pure true : m Bool) else pure false) = pure := by
      funext b; cases b <;> rfl
    simp [allM, toList, List.allM_cons, List.allM_nil, h]
  | .node x l r => by
    simp only [allM, toList, List.allM_cons, List.allM_append', allM_order p l, allM_order p r]

theorem anyM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool) :
    ∀ (t : Tree α), t.anyM p = t.toList.anyM p
  | .leaf x => by
    have h : (fun b : Bool => if b = true then (pure true : m Bool) else pure false) = pure := by
      funext b; cases b <;> rfl
    simp [anyM, toList, List.anyM_cons, List.anyM_nil, h]
  | .node x l r => by
    simp only [anyM, toList, List.anyM_cons, List.anyM_append', anyM_order p l, anyM_order p r]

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

def allM {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool) (s : SkewList α) : m Bool :=
  s.trees.allM (fun q => q.2.allM p)

def anyM {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool) (s : SkewList α) : m Bool :=
  s.trees.anyM (fun q => q.2.anyM p)

theorem allM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool)
    (s : SkewList α) : s.allM p = s.toList.allM p := by
  rcases s with ⟨n, ts⟩
  simp only [allM, toList]
  induction ts with
  | nil => simp [List.allM_nil]
  | cons q rest ih =>
    simp only [Tree.allM_order] at ih
    simp only [List.allM_cons, List.flatMap_cons, List.allM_append', Tree.allM_order, ih]

theorem anyM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (p : α → m Bool)
    (s : SkewList α) : s.anyM p = s.toList.anyM p := by
  rcases s with ⟨n, ts⟩
  simp only [anyM, toList]
  induction ts with
  | nil => simp [List.anyM_nil]
  | cons q rest ih =>
    simp only [Tree.anyM_order] at ih
    simp only [List.anyM_cons, List.flatMap_cons, List.anyM_append', Tree.anyM_order, ih]

end SkewList

end SkewModel
