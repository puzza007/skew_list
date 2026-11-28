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

/-- Root, then left, then right, as `skew_list:map_tree/3`. -/
def mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : Tree α → m (Tree β)
  | .leaf x => do
    let y ← f x
    pure (.leaf y)
  | .node x l r => do
    let y ← f x
    let l' ← mapM f l
    let r' ← mapM f r
    pure (.node y l' r')

theorem mapM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β) :
    ∀ (t : Tree α), toList <$> t.mapM f = t.toList.mapM f
  | .leaf x => by simp [mapM, toList]
  | .node x l r => by
    simp only [mapM, toList, List.mapM_cons, List.mapM_append, ← mapM_order f l, ← mapM_order f r,
      map_bind, bind_assoc, bind_map_left, pure_bind, map_pure]

theorem mapM_shaped {α β : Type} {ε : Type} (f : α → Except ε β) :
    ∀ (t : Tree α) (t' : Tree β) (w : Nat), t.mapM f = .ok t' → (t'.Shaped w ↔ t.Shaped w)
  | .leaf x, t', w, h => by
    simp only [mapM, bind, Except.bind] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y => rw [hx] at h; cases h; simp [shaped_leaf]
  | .node x l r, t', w, h => by
    simp only [mapM, bind, Except.bind] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok l' =>
        rw [hl] at h
        cases hr : r.mapM f with
        | error e => rw [hr] at h; cases h
        | ok r' =>
          rw [hr] at h; cases h
          simp only [shaped_node, mapM_shaped f l l' (w / 2) hl, mapM_shaped f r r' (w / 2) hr]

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

/-- One spine entry, as `skew_list:map_spine/2` maps it. -/
def mapEntry {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (p : Nat × Tree α) :
    m (Nat × Tree β) := do
  let t ← p.2.mapM f
  pure (p.1, t)

def mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (s : SkewList α) : m (SkewList β) := do
  let ts ← s.trees.mapM (mapEntry f)
  pure ⟨s.len, ts⟩

theorem mapM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β)
    (s : SkewList α) : toList <$> s.mapM f = s.toList.mapM f := by
  rcases s with ⟨n, ts⟩
  simp only [mapM, toList, map_bind, map_pure]
  induction ts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.mapM_cons, List.flatMap_cons, List.mapM_append, ← ih, ← Tree.mapM_order, mapEntry,
      bind_assoc, pure_bind, bind_map_left]

theorem mapEntries_ok {α β ε : Type} (f : α → Except ε β) :
    ∀ (ts : List (Nat × Tree α)) (ts' : List (Nat × Tree β)), ts.mapM (mapEntry f) = .ok ts' →
      ts'.map Prod.fst = ts.map Prod.fst ∧
        ((∀ p ∈ ts, p.2.Shaped p.1) → ∀ p ∈ ts', p.2.Shaped p.1)
  | [], ts', h => by cases h; simp
  | p :: rest, ts', h => by
    have hentry : ∀ q, mapEntry f p = .ok q → q.1 = p.1 ∧ p.2.mapM f = .ok q.2 := by
      intro q hq
      simp only [mapEntry, bind, Except.bind] at hq
      cases ht : p.2.mapM f with
      | error e => rw [ht] at hq; cases hq
      | ok t' => rw [ht] at hq; cases hq; exact ⟨rfl, rfl⟩
    cases he : mapEntry f p with
    | error e => simp [List.mapM_cons, he, bind, Except.bind] at h
    | ok q =>
      cases hr : rest.mapM (mapEntry f) with
      | error e => simp [List.mapM_cons, he, hr, bind, Except.bind] at h
      | ok rest' =>
        simp only [List.mapM_cons, he, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hq1, hq2⟩ := hentry q he
        have ih := mapEntries_ok f rest rest' hr
        refine ⟨by simp [ih.1, hq1], fun hs r hrm => ?_⟩
        simp only [List.mem_cons] at hrm
        rcases hrm with rfl | hrm
        · rw [hq1]; exact (Tree.mapM_shaped f p.2 r.2 p.1 hq2).mpr (hs p (by simp))
        · exact ih.2 (fun q hq => hs q (by simp [hq])) r hrm

theorem mapM_valid {α β ε : Type} (f : α → Except ε β) {s : SkewList α} {s' : SkewList β}
    (hv : s.Valid) (h : s.mapM f = .ok s') : s'.Valid := by
  rcases s with ⟨n, ts⟩
  simp only [mapM, bind, Except.bind] at h
  cases hts : ts.mapM (mapEntry f) with
  | error e => rw [hts] at h; cases h
  | ok ts' =>
    rw [hts] at h; cases h
    obtain ⟨hfst, hsh⟩ := mapEntries_ok f ts ts' hts
    obtain ⟨h1, h2, h3⟩ := hv
    exact ⟨hsh h1, by rw [hfst]; exact h2, by rw [hfst]; exact h3⟩

end SkewList

end SkewModel
