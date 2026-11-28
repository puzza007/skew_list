module

public import SkewModel.Index

@[expose] public section

namespace SkewModel

/-! ## `nthtail`: dropping `k` elements equals `k` calls of `tl` -/

def List.nthtailE {α : Type} (n : Int) (xs : List α) : Except SkewError (List α) :=
  if 0 ≤ n ∧ n ≤ xs.length then .ok (xs.drop n.toNat) else .error .functionClause

theorem List.nthtailE_succ {α : Type} (k : Int) (x : α) (xs : List α) (hk : 1 ≤ k) :
    List.nthtailE k (x :: xs) = List.nthtailE (k - 1) xs := by
  unfold List.nthtailE
  have e : k.toNat = (k - 1).toNat + 1 := by omega
  by_cases h : k - 1 ≤ xs.length
  · rw [ite_eq_left (by simp; omega), ite_eq_left (by omega), e, List.drop_succ_cons]
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by omega)]

theorem List.nthtailE_nil {α : Type} (k : Int) :
    List.nthtailE k ([] : List α) = if k = 0 then .ok [] else .error .functionClause := by
  unfold List.nthtailE
  by_cases h : k = 0
  · subst h; simp
  · rw [ite_eq_right (by simp; omega), ite_eq_right h]

theorem List.nthtailE_one {α : Type} (x : α) (xs : List α) : List.nthtailE 1 (x :: xs) = .ok xs := by
  rw [List.nthtailE_succ 1 x xs (by omega)]; unfold List.nthtailE; simp

theorem List.nthtailE_zero {α : Type} (xs : List α) : List.nthtailE 0 xs = .ok xs := by
  unfold List.nthtailE; simp

theorem List.nthtailE_neg {α : Type} (k : Int) (xs : List α) (h : k < 0) :
    List.nthtailE k xs = .error .functionClause := by
  unfold List.nthtailE; rw [ite_eq_right (by omega)]

namespace SkewList

open Tree

/-- `k` calls of `tlTrees`. -/
def tlN {α : Type} : Nat → List (Nat × Tree α) → List (Nat × Tree α)
  | 0, ts => ts
  | k + 1, ts => tlN k (tlTrees ts)

theorem tlN_add {α : Type} : ∀ (a b : Nat) (ts : List (Nat × Tree α)), tlN (a + b) ts = tlN b (tlN a ts)
  | 0, b, ts => by simp [tlN]
  | a + 1, b, ts => by rw [show a + 1 + b = (a + b) + 1 by omega]; simp [tlN, tlN_add a b]

theorem tlN_whole {α : Type} : ∀ (w : Nat) (t : Tree α) (rest : List (Nat × Tree α)), t.Shaped w →
    tlN w ((w, t) :: rest) = rest
  | w, .leaf _, rest, h => by rw [shaped_leaf] at h; subst h; rfl
  | w, .node x l r, rest, h => by
    have h' := h
    rw [shaped_node] at h'
    obtain ⟨_, _, hl, hr⟩ := h'
    have hw : w = (w / 2 + w / 2) + 1 := by omega
    calc tlN w ((w, node x l r) :: rest)
        = tlN ((w / 2 + w / 2) + 1) ((w, node x l r) :: rest) :=
          congrArg (fun k => tlN k ((w, node x l r) :: rest)) hw
      _ = tlN (w / 2 + w / 2) ((w / 2, l) :: (w / 2, r) :: rest) := rfl
      _ = tlN (w / 2) (tlN (w / 2) ((w / 2, l) :: (w / 2, r) :: rest)) := tlN_add _ _ _
      _ = rest := by rw [tlN_whole _ l _ hl, tlN_whole _ r _ hr]

def dropTree {α : Type} : Nat → Nat → Tree α → List (Nat × Tree α) → List (Nat × Tree α)
  | w, 0, t, rest => (w, t) :: rest
  | _, _ + 1, .leaf _, rest => rest
  | w, k + 1, .node _ l r, rest =>
    if w / 2 ≤ k then dropTree (w / 2) (k - w / 2) r rest else dropTree (w / 2) k l ((w / 2, r) :: rest)

theorem dropTree_eq {α : Type} : ∀ (w k : Nat) (t : Tree α) (rest : List (Nat × Tree α)), t.Shaped w →
    k < w → dropTree w k t rest = tlN k ((w, t) :: rest)
  | w, 0, t, rest, _, _ => by simp [dropTree, tlN]
  | w, _ + 1, .leaf _, rest, h, hk => by rw [shaped_leaf] at h; omega
  | w, k + 1, .node x l r, rest, h, hk => by
    have h' := h
    rw [shaped_node] at h'
    obtain ⟨_, _, hl, hr⟩ := h'
    simp only [dropTree, tlN, tlTrees]
    split
    · rename_i hc
      rw [dropTree_eq (w / 2) (k - w / 2) r rest hr (by omega)]
      rw [show k = w / 2 + (k - w / 2) by omega, tlN_add, tlN_whole _ l _ hl]
      congr 1; omega
    · rw [dropTree_eq (w / 2) k l _ hl (by omega)]

def dropTrees {α : Type} : Nat → List (Nat × Tree α) → List (Nat × Tree α)
  | 0, ts => ts
  | _ + 1, [] => []
  | k + 1, (w, t) :: rest => if w ≤ k + 1 then dropTrees (k + 1 - w) rest else dropTree w (k + 1) t rest

theorem dropTrees_eq {α : Type} : ∀ (k : Nat) (ts : List (Nat × Tree α)), (∀ p ∈ ts, p.2.Shaped p.1) →
    k ≤ (ts.map Prod.fst).sum → dropTrees k ts = tlN k ts
  | 0, ts, _, _ => by cases ts <;> simp [dropTrees, tlN]
  | k + 1, [], _, hk => by simp at hk
  | k + 1, (w, t) :: rest, hs, hk => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    simp only [dropTrees]
    split
    · rename_i hc
      simp at hk
      rw [dropTrees_eq _ rest (fun p hp => hs p (by simp [hp])) (by omega)]
      rw [show k + 1 = w + (k + 1 - w) by omega, tlN_add, tlN_whole _ _ _ ht]
      congr 1; omega
    · rw [dropTree_eq _ _ _ _ ht (by omega)]

theorem tlN_spec {α : Type} : ∀ (k : Nat) (s : SkewList α), s.Valid → k ≤ s.len →
    (⟨s.len - k, tlN k s.trees⟩ : SkewList α).Valid ∧
      (⟨s.len - k, tlN k s.trees⟩ : SkewList α).toList = s.toList.drop k
  | 0, s, h, _ => by simpa [tlN] using ⟨h, rfl⟩
  | k + 1, s, h, hk => by
    have hne : s.trees ≠ [] := by
      intro he; have := h.2.2; rw [he] at this; simp at this; omega
    have htl : s.tl = .ok ⟨s.len - 1, tlTrees s.trees⟩ := by
      cases hts : s.trees with | nil => exact absurd hts hne | cons _ _ => simp [tl, hts]
    have hv1 := tl_valid h htl
    have hc := tl_correct s
    rw [htl] at hc
    simp only [Except.map] at hc
    obtain ⟨v, e⟩ := tlN_spec k ⟨s.len - 1, tlTrees s.trees⟩ hv1 (by simp; omega)
    simp only at v e
    refine ⟨by simpa [tlN, show s.len - 1 - k = s.len - (k + 1) by omega] using v, ?_⟩
    simp only [tlN, show s.len - (k + 1) = s.len - 1 - k by omega, e]
    cases hl : s.toList with
    | nil => rw [hl] at hc; simp [List.tlE] at hc
    | cons y ys => rw [hl] at hc; simp [List.tlE] at hc; simp [hc]

def nthtail {α : Type} (n : Int) (s : SkewList α) : Except SkewError (SkewList α) :=
  if n = 0 then .ok s
  else if 1 ≤ n ∧ n ≤ s.len then .ok ⟨s.len - n.toNat, dropTrees n.toNat s.trees⟩
  else .error .functionClause

theorem nthtail_spec {α : Type} {s : SkewList α} (h : s.Valid) {n : Int} (h0 : 0 ≤ n) (hn : n ≤ s.len) :
    ∃ s', s.nthtail n = .ok s' ∧ s'.Valid ∧ s'.toList = s.toList.drop n.toNat := by
  by_cases hz : n = 0
  · subst hz; exact ⟨s, by simp [nthtail], h, by simp⟩
  · have hd := dropTrees_eq n.toNat s.trees h.1 (by have := h.2.2; omega)
    obtain ⟨v, e⟩ := tlN_spec n.toNat s h (by omega)
    refine ⟨⟨s.len - n.toNat, dropTrees n.toNat s.trees⟩,
      by simp [nthtail, hz, show 1 ≤ n by omega, hn], ?_, ?_⟩
    · rw [hd]; exact v
    · rw [hd]; exact e

theorem nthtail_valid {α : Type} {s s' : SkewList α} (h : s.Valid) {n : Int}
    (hu : s.nthtail n = .ok s') : s'.Valid := by
  by_cases hr : 0 ≤ n ∧ n ≤ s.len
  · obtain ⟨s'', hs, hv, _⟩ := nthtail_spec h hr.1 hr.2
    rw [hs] at hu; cases hu; exact hv
  · have : s.nthtail n = .error .functionClause := by
      simp only [nthtail]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this] at hu; cases hu

theorem nthtail_correct {α : Type} {s : SkewList α} (h : s.Valid) (n : Int) :
    (s.nthtail n).map toList = List.nthtailE n s.toList := by
  have hlen := length_correct h
  by_cases hr : 0 ≤ n ∧ n ≤ s.len
  · obtain ⟨s', hs', _, e⟩ := nthtail_spec h hr.1 hr.2
    rw [hs']
    simp [Except.map, e, List.nthtailE, hr.1, show n ≤ (s.toList.length : Int) by omega]
  · have : s.nthtail n = .error .functionClause := by
      simp only [nthtail]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]
    simp [Except.map, List.nthtailE]
    omega

end SkewList

end SkewModel
