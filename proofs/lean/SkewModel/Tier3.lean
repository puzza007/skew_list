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

/-! ### duplicate -/

/-- A complete-tree size: `2^(k+1) - 1`. -/
def Perfect (w : Nat) : Prop := ∃ k : Nat, w = 2 ^ (k + 1) - 1

theorem perfect_one : Perfect 1 := ⟨0, rfl⟩

theorem perfect_next {w : Nat} (h : Perfect w) : Perfect (2 * w + 1) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k + 1, ?_⟩
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

theorem perfect_pos {w : Nat} (h : Perfect w) : 1 ≤ w := by
  obtain ⟨k, rfl⟩ := h
  have : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  omega

theorem perfect_odd {w : Nat} (h : Perfect w) : w % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; simp
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

theorem perfect_half {w : Nat} (h : Perfect w) (h2 : 2 ≤ w) : Perfect (w / 2) := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => simp at h2
  | succ j =>
    refine ⟨j, ?_⟩
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, Nat.pow_succ]
    omega

namespace Tree

/-- A complete tree of size `w` holding `x` everywhere. -/
def dupW {α : Type} (w : Nat) (x : α) : Tree α :=
  if w ≤ 1 then .leaf x else .node x (dupW (w / 2) x) (dupW (w / 2) x)
termination_by w
decreasing_by all_goals omega

theorem dupW_spec {α : Type} (x : α) (w : Nat) (hp : Perfect w) :
    (dupW w x).Shaped w ∧ (dupW w x).toList = List.replicate w x := by
  have h1 := perfect_pos hp
  by_cases hw : w ≤ 1
  · have : w = 1 := by omega
    subst this
    rw [dupW, if_pos (Nat.le_refl 1)]
    exact ⟨by simp [Shaped], rfl⟩
  · rw [dupW, if_neg hw]
    have hh := perfect_half hp (by omega)
    obtain ⟨hs, ht⟩ := dupW_spec x (w / 2) hh
    have hodd := perfect_odd hp
    refine ⟨?_, ?_⟩
    · rw [shaped_node]; exact ⟨by omega, hodd, hs, hs⟩
    · simp only [toList, ht, List.replicate_append_replicate]
      have h : w / 2 + w / 2 + 1 = w := by omega
      conv => rhs; rw [← h]
      simp [List.replicate_succ]
termination_by w
decreasing_by omega

end Tree

/-- The largest complete-tree size reachable from `w` by `w ↦ 2w + 1` that
stays at most `n`, as `skew_list:top_size/2`. -/
def topSize (n w : Nat) : Nat :=
  if 2 * w + 1 ≤ n then topSize n (2 * w + 1) else w
termination_by n - w
decreasing_by omega

theorem topSize_spec (n w : Nat) (hp : Perfect w) : Perfect (topSize n w) ∧ n < 2 * topSize n w + 1 := by
  rw [topSize]
  split
  · exact topSize_spec n (2 * w + 1) (perfect_next hp)
  · exact ⟨hp, by omega⟩
termination_by n - w
decreasing_by omega

/-- The canonical spine sizes, as `skew_list:spine_sizes/3`: take the largest
size that fits, from the largest down, consing onto `acc`. -/
def greedy (n w : Nat) (acc : List Nat) : List Nat :=
  if n = 0 then acc
  else if w = 0 then acc
  else if w ≤ n then greedy (n - w) w (w :: acc)
  else greedy n (w / 2) acc
termination_by 2 * n + w
decreasing_by all_goals omega

/-- After taking `w`, at most `w` is left, so only the last size can repeat. -/
theorem greedy_inv (n w : Nat) (acc : List Nat) (hw : n = 0 ∨ (Perfect w ∧ n < 2 * w + 1))
    (hacc : ∀ a ∈ acc, Perfect a) (hhead : ∀ a ∈ acc.head?, n ≤ a)
    (hasc : 0 < n → SkewList.Ascending acc) (hok : SkewList.SpineOk acc) :
    (∀ a ∈ greedy n w acc, Perfect a) ∧ SkewList.SpineOk (greedy n w acc) ∧
      (greedy n w acc).sum = n + acc.sum := by
  rw [greedy]
  by_cases hn : n = 0
  · subst hn; exact ⟨hacc, hok, by simp⟩
  · rw [if_neg hn]
    obtain ⟨hp, hlt⟩ := hw.resolve_left hn
    have h1 := perfect_pos hp
    rw [if_neg (by omega)]
    by_cases hle : w ≤ n
    · rw [if_pos hle]
      obtain ⟨i1, i2, i3⟩ := greedy_inv (n - w) w (w :: acc)
        (if h : n - w = 0 then Or.inl h else Or.inr ⟨hp, by omega⟩)
        (by intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
            · exact hp
            · exact hacc a ha)
        (by intro a ha; simp at ha; omega)
        (by
          intro hpos
          cases acc with
          | nil => simp [SkewList.Ascending]
          | cons a rest =>
            have ha := hhead a (by simp)
            exact ⟨by omega, hasc (by omega)⟩)
        (by
          cases acc with
          | nil => simp [SkewList.SpineOk]
          | cons a rest =>
            have ha := hhead a (by simp)
            exact ⟨by omega, hasc (by omega)⟩)
      exact ⟨i1, i2, by rw [i3]; simp; omega⟩
    · rw [if_neg hle]
      have hh := perfect_half hp (by omega)
      have hodd := perfect_odd hp
      exact greedy_inv n (w / 2) acc (Or.inr ⟨hh, by omega⟩) hacc hhead hasc hok
termination_by 2 * n + w
decreasing_by all_goals omega

/-- The canonical spine sizes of a skew list of `n` elements. -/
def sizes (n : Nat) : List Nat := greedy n (topSize n 1) []

theorem sizes_spec (n : Nat) :
    (∀ a ∈ sizes n, Perfect a) ∧ SkewList.SpineOk (sizes n) ∧ (sizes n).sum = n := by
  unfold sizes
  obtain ⟨hp, hlt⟩ := topSize_spec n 1 perfect_one
  obtain ⟨i1, i2, i3⟩ := greedy_inv n (topSize n 1) []
    (if h : n = 0 then Or.inl h else Or.inr ⟨hp, hlt⟩)
    (by simp) (by simp) (by simp [SkewList.Ascending]) (by simp [SkewList.SpineOk])
  exact ⟨i1, i2, by simpa using i3⟩

theorem flatMap_replicate {α : Type} (x : α) : ∀ (ts : List (Nat × Tree α)),
    (∀ p ∈ ts, p.2.toList = List.replicate p.1 x) →
      ts.flatMap (fun p => p.2.toList) = List.replicate (ts.map Prod.fst).sum x
  | [], _ => rfl
  | p :: rest, h => by
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, h p (by simp),
      flatMap_replicate x rest (fun q hq => h q (by simp [hq])), List.replicate_append_replicate]

/-- The model of `skew_list:duplicate/2`: shared complete trees of the
canonical sizes. -/
def SkewList.duplicate {α : Type} (n : Nat) (x : α) : SkewList α :=
  ⟨n, (sizes n).map fun w => (w, Tree.dupW w x)⟩

theorem SkewList.duplicate_spec {α : Type} (n : Nat) (x : α) :
    (SkewList.duplicate n x).Valid ∧ (SkewList.duplicate n x).toList = List.replicate n x := by
  obtain ⟨hp, hok, hsum⟩ := sizes_spec n
  have hfst : ((sizes n).map fun w => (w, Tree.dupW w x)).map Prod.fst = sizes n := by
    simp [List.map_map, Function.comp_def]
  have hall : ∀ p ∈ (sizes n).map (fun w => (w, Tree.dupW w x)),
      p.2.Shaped p.1 ∧ p.2.toList = List.replicate p.1 x := by
    intro p hp'
    simp only [List.mem_map] at hp'
    obtain ⟨w, hw, rfl⟩ := hp'
    exact Tree.dupW_spec x w (hp w hw)
  refine ⟨⟨fun p hp' => (hall p hp').1, by simp only [SkewList.duplicate]; rw [hfst]; exact hok,
    by simp only [SkewList.duplicate]; rw [hfst, hsum]⟩, ?_⟩
  simp only [SkewList.duplicate, SkewList.toList]
  rw [flatMap_replicate x _ (fun p hp' => (hall p hp').2), hfst, hsum]

end SkewModel
