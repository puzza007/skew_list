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

end SkewModel
