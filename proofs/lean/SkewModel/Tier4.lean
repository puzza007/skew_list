module

public import SkewModel.Tier3

@[expose] public section

namespace SkewModel

/-! ## Tier 4 model facts -/

namespace Tree

/-- Pairs two trees node by node, as `skew_list:zip_tree/3`. Trees of the same
shape are the only ones zipped; the mismatched cases are never reached. -/
def zipWith {α β γ : Type} (f : α → β → γ) : Tree α → Tree β → Tree γ
  | .leaf a, .leaf b => .leaf (f a b)
  | .node a l r, .node b l' r' => .node (f a b) (zipWith f l l') (zipWith f r r')
  | .leaf a, .node b _ _ => .leaf (f a b)
  | .node a _ _, .leaf b => .leaf (f a b)

theorem zipWith_spec {α β γ : Type} (f : α → β → γ) :
    ∀ (w : Nat) (a : Tree α) (b : Tree β), a.Shaped w → b.Shaped w →
      (zipWith f a b).Shaped w ∧ (zipWith f a b).toList = List.zipWith f a.toList b.toList
  | w, .leaf x, .leaf y, ha, _ => by
    rw [shaped_leaf] at ha; subst ha
    exact ⟨by simp [Shaped, zipWith], rfl⟩
  | w, .node x l r, .node y l' r', ha, hb => by
    rw [shaped_node] at ha hb
    obtain ⟨h3, hodd, hl, hr⟩ := ha
    obtain ⟨_, _, hl', hr'⟩ := hb
    obtain ⟨sl, tl⟩ := zipWith_spec f (w / 2) l l' hl hl'
    obtain ⟨sr, tr⟩ := zipWith_spec f (w / 2) r r' hr hr'
    refine ⟨by rw [zipWith, shaped_node]; exact ⟨h3, hodd, sl, sr⟩, ?_⟩
    simp only [zipWith, toList, List.zipWith_cons_cons, tl, tr,
      List.zipWith_append ((shaped_length hl).trans (shaped_length hl').symm)]
  | w, .leaf _, .node _ _ _, ha, hb => by
    rw [shaped_leaf] at ha; rw [shaped_node] at hb; omega
  | w, .node _ _ _, .leaf _, ha, hb => by
    rw [shaped_node] at ha; rw [shaped_leaf] at hb; omega

end Tree

namespace SkewList

/-- Pairs two spines tree by tree, as `skew_list:zip_spine/2`. -/
def zipSpine {α β γ : Type} (f : α → β → γ) :
    List (Nat × Tree α) → List (Nat × Tree β) → List (Nat × Tree γ)
  | (w, a) :: as, (_, b) :: bs => (w, Tree.zipWith f a b) :: zipSpine f as bs
  | _, _ => []

def zipWith {α β γ : Type} (f : α → β → γ) (s1 : SkewList α) (s2 : SkewList β) : SkewList γ :=
  ⟨s1.len, zipSpine f s1.trees s2.trees⟩

theorem zipSpine_spec {α β γ : Type} (f : α → β → γ) :
    ∀ (as : List (Nat × Tree α)) (bs : List (Nat × Tree β)), as.map Prod.fst = bs.map Prod.fst →
      (∀ p ∈ as, p.2.Shaped p.1) → (∀ p ∈ bs, p.2.Shaped p.1) →
      (zipSpine f as bs).map Prod.fst = as.map Prod.fst ∧ (∀ p ∈ zipSpine f as bs, p.2.Shaped p.1) ∧
        (zipSpine f as bs).flatMap (fun p => p.2.toList) =
          List.zipWith f (as.flatMap (fun p => p.2.toList)) (bs.flatMap (fun p => p.2.toList))
  | [], [], _, _, _ => by simp [zipSpine]
  | (w, a) :: as, (w', b) :: bs, hsz, ha, hb => by
    simp only [List.map_cons, List.cons.injEq] at hsz
    obtain ⟨rfl, hsz⟩ := hsz
    have hsa := ha (w, a) (by simp)
    have hsb := hb (w, b) (by simp)
    obtain ⟨st, tt⟩ := Tree.zipWith_spec f w a b hsa hsb
    obtain ⟨i1, i2, i3⟩ := zipSpine_spec f as bs hsz (fun p hp => ha p (by simp [hp])) (fun p hp => hb p (by simp [hp]))
    refine ⟨by simp [zipSpine, i1], ?_, ?_⟩
    · intro p hp
      simp only [zipSpine, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact st
      · exact i2 p hp
    · simp only [zipSpine, List.flatMap_cons, tt, i3,
        List.zipWith_append ((Tree.shaped_length hsa).trans (Tree.shaped_length hsb).symm)]
  | [], _ :: _, hsz, _, _ => by simp at hsz
  | _ :: _, [], hsz, _, _ => by simp at hsz

/-- The shape alone: every element replaced by `()`. -/
def erase {α : Type} (s : SkewList α) : SkewList Unit :=
  ⟨s.len, s.trees.map (fun p => (p.1, Tree.zipWith (fun _ _ => ()) p.2 p.2))⟩

theorem erase_valid {α : Type} {s : SkewList α} (h : s.Valid) : s.erase.Valid := by
  obtain ⟨hs, hok, hlen⟩ := h
  have hmap : s.erase.trees.map Prod.fst = s.trees.map Prod.fst := by simp [erase]
  refine ⟨?_, by rw [hmap]; exact hok, by rw [hmap]; exact hlen⟩
  intro p hp
  simp only [erase, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (Tree.zipWith_spec _ q.1 q.2 q.2 (hs q hq) (hs q hq)).1

/-- Valid skew lists of the same length have the same spine sizes, whatever
their element types. -/
theorem same_sizes {α β : Type} {s1 : SkewList α} {s2 : SkewList β} (h1 : s1.Valid) (h2 : s2.Valid)
    (hl : s1.len = s2.len) : s1.trees.map Prod.fst = s2.trees.map Prod.fst := by
  have := canonical_unique s1.len (erase_valid h1) (erase_valid h2) rfl (by simp [erase, hl])
  have e : ∀ {δ : Type} (t : SkewList δ), t.erase.trees.map Prod.fst = t.trees.map Prod.fst := by
    intro δ t; simp [erase]
  rw [← e s1, ← e s2]; exact this

theorem zipWith_spec {α β γ : Type} (f : α → β → γ) {s1 : SkewList α} {s2 : SkewList β}
    (h1 : s1.Valid) (h2 : s2.Valid) (hl : s1.len = s2.len) :
    (zipWith f s1 s2).Valid ∧ (zipWith f s1 s2).toList = List.zipWith f s1.toList s2.toList := by
  have hsz := same_sizes h1 h2 hl
  obtain ⟨i1, i2, i3⟩ := zipSpine_spec f s1.trees s2.trees hsz h1.1 h2.1
  obtain ⟨_, hok, hlen⟩ := h1
  exact ⟨⟨i2, by simp only [zipWith]; rw [i1]; exact hok, by simp only [zipWith]; rw [i1]; exact hlen⟩, i3⟩

end SkewList

/-! ### mapfoldl and mapfoldr -/

namespace List

/-- `lists:mapfoldl/3` in a monad: `f x s` gives `(y, s')`, first to last. -/
def mapAccLM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) : σ → List α → m (List β × σ)
  | s, [] => pure ([], s)
  | s, x :: xs => do
    let (y, s1) ← f x s
    let (ys, s2) ← mapAccLM f s1 xs
    pure (y :: ys, s2)

/-- `lists:mapfoldr/3` in a monad: last to first. -/
def mapAccRM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) : σ → List α → m (List β × σ)
  | s, [] => pure ([], s)
  | s, x :: xs => do
    let (ys, s1) ← mapAccRM f s xs
    let (y, s2) ← f x s1
    pure (y :: ys, s2)

theorem mapAccLM_append {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    ∀ (s : σ) (l1 l2 : List α), mapAccLM f s (l1 ++ l2) =
      (do let (a, s1) ← mapAccLM f s l1; let (b, s2) ← mapAccLM f s1 l2; pure (a ++ b, s2))
  | s, [], l2 => by simp [mapAccLM]
  | s, x :: xs, l2 => by
    simp only [List.cons_append, mapAccLM, bind_assoc, pure_bind]
    congr 1; funext p
    rw [mapAccLM_append f p.2 xs l2]
    simp [bind_assoc]

theorem mapAccRM_append {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    ∀ (s : σ) (l1 l2 : List α), mapAccRM f s (l1 ++ l2) =
      (do let (b, s1) ← mapAccRM f s l2; let (a, s2) ← mapAccRM f s1 l1; pure (a ++ b, s2))
  | s, [], l2 => by simp [mapAccRM]
  | s, x :: xs, l2 => by
    simp only [List.cons_append, mapAccRM, mapAccRM_append f s xs l2, bind_assoc, pure_bind]

end List

namespace Tree

/-- Root, then left, then right, as `skew_list:mapfoldl_tree/4`. -/
def mapAccLM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) : σ → Tree α → m (Tree β × σ)
  | s, .leaf x => do
    let (y, s1) ← f x s
    pure (.leaf y, s1)
  | s, .node x l r => do
    let (y, s1) ← f x s
    let (l', s2) ← mapAccLM f s1 l
    let (r', s3) ← mapAccLM f s2 r
    pure (.node y l' r', s3)

/-- Right, then left, then root, as `skew_list:mapfoldr_tree/4`. -/
def mapAccRM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) : σ → Tree α → m (Tree β × σ)
  | s, .leaf x => do
    let (y, s1) ← f x s
    pure (.leaf y, s1)
  | s, .node x l r => do
    let (r', s1) ← mapAccRM f s r
    let (l', s2) ← mapAccRM f s1 l
    let (y, s3) ← f x s2
    pure (.node y l' r', s3)

theorem mapAccLM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    ∀ (s : σ) (t : Tree α), (fun p => (p.1.toList, p.2)) <$> t.mapAccLM f s = List.mapAccLM f s t.toList
  | s, .leaf x => by simp [mapAccLM, toList, List.mapAccLM]
  | s, .node x l r => by
    simp only [mapAccLM, toList, List.mapAccLM, List.mapAccLM_append, map_bind, bind_assoc, pure_bind, map_pure]
    congr 1; funext p
    rw [← mapAccLM_order f p.2 l]
    simp only [bind_map_left, map_bind]
    congr 1; funext q
    rw [← mapAccLM_order f q.2 r]
    simp [bind_map_left]

theorem mapAccRM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    ∀ (s : σ) (t : Tree α), (fun p => (p.1.toList, p.2)) <$> t.mapAccRM f s = List.mapAccRM f s t.toList
  | s, .leaf x => by simp [mapAccRM, toList, List.mapAccRM]
  | s, .node x l r => by
    simp only [mapAccRM, toList, List.mapAccRM, List.mapAccRM_append, map_bind, bind_assoc, pure_bind, map_pure]
    rw [← mapAccRM_order f s r]
    simp only [bind_map_left]
    congr 1; funext p
    rw [← mapAccRM_order f p.2 l]
    simp [bind_map_left]

end Tree

namespace SkewList

def spineAccLM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    σ → List (Nat × Tree α) → m (List (Nat × Tree β) × σ)
  | s, [] => pure ([], s)
  | s, (w, t) :: rest => do
    let (t', s1) ← t.mapAccLM f s
    let (rest', s2) ← spineAccLM f s1 rest
    pure ((w, t') :: rest', s2)

def spineAccRM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) :
    σ → List (Nat × Tree α) → m (List (Nat × Tree β) × σ)
  | s, [] => pure ([], s)
  | s, (w, t) :: rest => do
    let (rest', s1) ← spineAccRM f s rest
    let (t', s2) ← t.mapAccRM f s1
    pure ((w, t') :: rest', s2)

def mapAccLM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) (s : σ) (sk : SkewList α) :
    m (SkewList β × σ) := do
  let (ts, s') ← spineAccLM f s sk.trees
  pure (⟨sk.len, ts⟩, s')

def mapAccRM {m : Type → Type} [Monad m] {α β σ : Type} (f : α → σ → m (β × σ)) (s : σ) (sk : SkewList α) :
    m (SkewList β × σ) := do
  let (ts, s') ← spineAccRM f s sk.trees
  pure (⟨sk.len, ts⟩, s')

theorem mapAccLM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ))
    (s : σ) (sk : SkewList α) : (fun p => (p.1.toList, p.2)) <$> sk.mapAccLM f s = List.mapAccLM f s sk.toList := by
  rcases sk with ⟨n, ts⟩
  simp only [mapAccLM, toList, map_bind, map_pure]
  induction ts generalizing s with
  | nil => simp [spineAccLM, List.mapAccLM]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    simp only [spineAccLM, List.flatMap_cons, List.mapAccLM_append, ← Tree.mapAccLM_order, bind_assoc,
      bind_map_left, pure_bind]
    congr 1; funext q
    rw [← ih q.2]
    simp [bind_assoc]

theorem mapAccRM_order {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type} (f : α → σ → m (β × σ))
    (s : σ) (sk : SkewList α) : (fun p => (p.1.toList, p.2)) <$> sk.mapAccRM f s = List.mapAccRM f s sk.toList := by
  rcases sk with ⟨n, ts⟩
  simp only [mapAccRM, toList, map_bind, map_pure]
  induction ts generalizing s with
  | nil => simp [spineAccRM, List.mapAccRM]
  | cons p rest ih =>
    obtain ⟨w, t⟩ := p
    simp only [spineAccRM, List.flatMap_cons, List.mapAccRM_append, bind_assoc, pure_bind]
    rw [← ih s]
    simp only [bind_map_left, bind_assoc, pure_bind]
    congr 1; funext q
    rw [← Tree.mapAccRM_order f q.2 t]
    simp [bind_map_left]

end SkewList

/-! Validity at `Except`: accumulating maps keep every tree's shape. -/

theorem Tree.mapAccLM_shaped {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) :
    ∀ (s : σ) (t : Tree α) (t' : Tree β) (s' : σ) (w : Nat), t.mapAccLM f s = .ok (t', s') →
      (t'.Shaped w ↔ t.Shaped w)
  | s, .leaf x, t', s', w, h => by
    simp only [Tree.mapAccLM, bind, Except.bind] at h
    cases hx : f x s with
    | error e => rw [hx] at h; cases h
    | ok p => rw [hx] at h; cases h; simp [Tree.shaped_leaf]
  | s, .node x l r, t', s', w, h => by
    simp only [Tree.mapAccLM, bind, Except.bind] at h
    cases hx : f x s with
    | error e => rw [hx] at h; cases h
    | ok p =>
      rw [hx] at h
      simp only at h
      cases hl : l.mapAccLM f p.2 with
      | error e => rw [hl] at h; cases h
      | ok q =>
        rw [hl] at h
        simp only at h
        cases hr : r.mapAccLM f q.2 with
        | error e => rw [hr] at h; cases h
        | ok u =>
          rw [hr] at h; cases h
          simp only [Tree.shaped_node, Tree.mapAccLM_shaped f p.2 l q.1 q.2 (w / 2) hl,
            Tree.mapAccLM_shaped f q.2 r u.1 u.2 (w / 2) hr]

theorem Tree.mapAccRM_shaped {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) :
    ∀ (s : σ) (t : Tree α) (t' : Tree β) (s' : σ) (w : Nat), t.mapAccRM f s = .ok (t', s') →
      (t'.Shaped w ↔ t.Shaped w)
  | s, .leaf x, t', s', w, h => by
    simp only [Tree.mapAccRM, bind, Except.bind] at h
    cases hx : f x s with
    | error e => rw [hx] at h; cases h
    | ok p => rw [hx] at h; cases h; simp [Tree.shaped_leaf]
  | s, .node x l r, t', s', w, h => by
    simp only [Tree.mapAccRM, bind, Except.bind] at h
    cases hr : r.mapAccRM f s with
    | error e => rw [hr] at h; cases h
    | ok u =>
      rw [hr] at h
      simp only at h
      cases hl : l.mapAccRM f u.2 with
      | error e => rw [hl] at h; cases h
      | ok q =>
        rw [hl] at h
        simp only at h
        cases hx : f x q.2 with
        | error e => rw [hx] at h; cases h
        | ok p =>
          rw [hx] at h; cases h
          simp only [Tree.shaped_node, Tree.mapAccRM_shaped f u.2 l q.1 q.2 (w / 2) hl,
            Tree.mapAccRM_shaped f s r u.1 u.2 (w / 2) hr]

theorem SkewList.spineAccLM_ok {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) :
    ∀ (s : σ) (ts : List (Nat × Tree α)) (ts' : List (Nat × Tree β)) (s' : σ),
      SkewList.spineAccLM f s ts = .ok (ts', s') →
        ts'.map Prod.fst = ts.map Prod.fst ∧ ((∀ p ∈ ts, p.2.Shaped p.1) → ∀ p ∈ ts', p.2.Shaped p.1)
  | s, [], ts', s', h => by cases h; simp
  | s, (w, t) :: rest, ts', s', h => by
    simp only [SkewList.spineAccLM, bind, Except.bind] at h
    cases ht : t.mapAccLM f s with
    | error e => rw [ht] at h; cases h
    | ok q =>
      rw [ht] at h
      simp only at h
      cases hr : SkewList.spineAccLM f q.2 rest with
      | error e => rw [hr] at h; cases h
      | ok u =>
        rw [hr] at h; cases h
        obtain ⟨i1, i2⟩ := SkewList.spineAccLM_ok f q.2 rest u.1 u.2 hr
        refine ⟨by simp [i1], fun hs p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact (Tree.mapAccLM_shaped f s t q.1 q.2 w ht).mpr (hs (w, t) (by simp))
        · exact i2 (fun p hp => hs p (by simp [hp])) p hp

theorem SkewList.spineAccRM_ok {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) :
    ∀ (s : σ) (ts : List (Nat × Tree α)) (ts' : List (Nat × Tree β)) (s' : σ),
      SkewList.spineAccRM f s ts = .ok (ts', s') →
        ts'.map Prod.fst = ts.map Prod.fst ∧ ((∀ p ∈ ts, p.2.Shaped p.1) → ∀ p ∈ ts', p.2.Shaped p.1)
  | s, [], ts', s', h => by cases h; simp
  | s, (w, t) :: rest, ts', s', h => by
    simp only [SkewList.spineAccRM, bind, Except.bind] at h
    cases hr : SkewList.spineAccRM f s rest with
    | error e => rw [hr] at h; cases h
    | ok u =>
      rw [hr] at h
      simp only at h
      cases ht : t.mapAccRM f u.2 with
      | error e => rw [ht] at h; cases h
      | ok q =>
        rw [ht] at h; cases h
        obtain ⟨i1, i2⟩ := SkewList.spineAccRM_ok f s rest u.1 u.2 hr
        refine ⟨by simp [i1], fun hs p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact (Tree.mapAccRM_shaped f u.2 t q.1 q.2 w ht).mpr (hs (w, t) (by simp))
        · exact i2 (fun p hp => hs p (by simp [hp])) p hp

theorem SkewList.mapAccLM_valid {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) {sk : SkewList α} {s : σ}
    {sk' : SkewList β} {s' : σ} (hv : sk.Valid) (h : sk.mapAccLM f s = .ok (sk', s')) : sk'.Valid := by
  rcases sk with ⟨n, ts⟩
  simp only [SkewList.mapAccLM, bind, Except.bind] at h
  cases hts : SkewList.spineAccLM f s ts with
  | error e => rw [hts] at h; cases h
  | ok q =>
    rw [hts] at h; cases h
    obtain ⟨i1, i2⟩ := SkewList.spineAccLM_ok f s ts q.1 q.2 hts
    obtain ⟨h1, h2, h3⟩ := hv
    exact ⟨i2 h1, by simp only []; rw [i1]; exact h2, by simp only []; rw [i1]; exact h3⟩

theorem SkewList.mapAccRM_valid {α β σ ε : Type} (f : α → σ → Except ε (β × σ)) {sk : SkewList α} {s : σ}
    {sk' : SkewList β} {s' : σ} (hv : sk.Valid) (h : sk.mapAccRM f s = .ok (sk', s')) : sk'.Valid := by
  rcases sk with ⟨n, ts⟩
  simp only [SkewList.mapAccRM, bind, Except.bind] at h
  cases hts : SkewList.spineAccRM f s ts with
  | error e => rw [hts] at h; cases h
  | ok q =>
    rw [hts] at h; cases h
    obtain ⟨i1, i2⟩ := SkewList.spineAccRM_ok f s ts q.1 q.2 hts
    obtain ⟨h1, h2, h3⟩ := hv
    exact ⟨i2 h1, by simp only []; rw [i1]; exact h2, by simp only []; rw [i1]; exact h3⟩

end SkewModel
