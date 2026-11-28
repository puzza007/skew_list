module

public import SkewModel.Sizes
public import SkewModel.Correct

@[expose] public section

namespace SkewModel

namespace SkewList

open Tree

/-! ## Validity is preserved -/

theorem ascending_tail {w : Nat} {ws : List Nat} (h : Ascending (w :: ws)) : Ascending ws := by
  cases ws with
  | nil => trivial
  | cons w2 rest => exact h.2

theorem ascending_spineOk {ws : List Nat} (h : Ascending ws) : SpineOk ws := by
  match ws, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => exact ⟨Nat.le_of_lt h.1, h.2⟩

theorem consTrees_valid {α : Type} (x : α) (ts : List (Nat × Tree α))
    (hs : ∀ p ∈ ts, p.2.Shaped p.1) (hspine : SpineOk (ts.map Prod.fst)) :
    (∀ p ∈ consTrees x ts, p.2.Shaped p.1) ∧ SpineOk ((consTrees x ts).map Prod.fst) ∧
      ((consTrees x ts).map Prod.fst).sum = (ts.map Prod.fst).sum + 1 := by
  match ts, hs, hspine with
  | [], _, _ => simp [consTrees, shaped_leaf, SpineOk]
  | [(w, t)], hs, _ =>
    have hw := shaped_pos (hs (w, t) (by simp))
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp [consTrees] at hp
      rcases hp with hp | hp
      · rw [hp]; simp [shaped_leaf]
      · rw [hp]; exact hs (w, t) (by simp)
    · simp [consTrees, SpineOk, Ascending]; omega
    · simp [consTrees]; omega
  | (w1, t1) :: (w2, t2) :: rest, hs, hspine =>
    have h1 := hs (w1, t1) (by simp)
    have h2 := hs (w2, t2) (by simp)
    have hrest : ∀ p ∈ rest, p.2.Shaped p.1 := fun p hp => hs p (by simp [hp])
    simp only [List.map, SpineOk] at hspine
    obtain ⟨hle, hasc⟩ := hspine
    by_cases heq : w1 = w2
    · subst heq
      have hw := shaped_pos h1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [consTrees, ite_true, List.mem_cons] at hp
        rcases hp with hp | hp
        · rw [hp]
          simp only [shaped_node]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [show (1 + w1 + w1) / 2 = w1 by omega]; exact h1
          · rw [show (1 + w1 + w1) / 2 = w1 by omega]; exact h2
        · exact hrest p hp
      · simp only [consTrees, ite_true, List.map]
        cases rest with
        | nil => trivial
        | cons p rest' =>
          rcases p with ⟨w3, t3⟩
          simp only [List.map, Ascending] at hasc
          obtain ⟨hlt, hasc'⟩ := hasc
          have h3 := hrest (w3, t3) (by simp)
          have := skewSize_next (shaped_skewSize h1) (shaped_skewSize h3) hlt
          exact ⟨by omega, hasc'⟩
      · simp [consTrees]; omega
    · have hw := shaped_pos h1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [consTrees, ite_eq_right_of_eq_false _ _ (eq_false heq), List.mem_cons] at hp
        rcases hp with hp | hp | hp | hp
        · rw [hp]; simp [shaped_leaf]
        · rw [hp]; exact h1
        · rw [hp]; exact h2
        · exact hrest p hp
      · simp only [consTrees, ite_eq_right_of_eq_false _ _ (eq_false heq), List.map, SpineOk, Ascending]
        exact ⟨by omega, by omega, hasc⟩
      · simp [consTrees, heq]; omega

theorem cons_valid {α : Type} (x : α) {s : SkewList α} (h : s.Valid) : (cons x s).Valid := by
  obtain ⟨hs, hspine, hlen⟩ := h
  obtain ⟨hs', hspine', hsum⟩ := consTrees_valid x s.trees hs hspine
  exact ⟨hs', hspine', by simp [cons, hsum, hlen]⟩

theorem tl_valid {α : Type} {s s' : SkewList α} (h : s.Valid) (htl : s.tl = .ok s') :
    s'.Valid := by
  rcases s with ⟨n, ts⟩
  obtain ⟨hs, hspine, hlen⟩ := h
  match ts, hs, hspine, hlen, htl with
  | [], _, _, _, htl => simp [tl] at htl
  | (w, leaf y) :: rest, hs, hspine, hlen, htl =>
    simp only [tl, tlTrees] at htl
    cases htl
    have hw : w = 1 := shaped_leaf.mp (hs (w, leaf y) (by simp))
    refine ⟨fun p hp => hs p (by simp [hp]), ?_, ?_⟩
    · cases rest with
      | nil => trivial
      | cons p rest' =>
        simp only [List.map, SpineOk] at hspine
        exact ascending_spineOk hspine.2
    · simp at hlen ⊢; omega
  | (w, node y l r) :: rest, hs, hspine, hlen, htl =>
    simp only [tl, tlTrees] at htl
    cases htl
    have hn := hs (w, node y l r) (by simp)
    rw [shaped_node] at hn
    obtain ⟨h3, hodd, hl, hr⟩ := hn
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact hl
      · rw [hp]; exact hr
      · exact hs p (by simp [hp])
    · simp only [List.map, SpineOk]
      refine ⟨Nat.le_refl _, ?_⟩
      cases rest with
      | nil => trivial
      | cons p rest' =>
        simp only [List.map, SpineOk] at hspine
        exact ⟨by omega, hspine.2⟩
    · simp at hlen ⊢; omega

theorem fromList_valid {α : Type} (xs : List α) : (fromList xs).Valid := by
  induction xs with
  | nil => exact new_valid
  | cons x xs ih => exact cons_valid x ih

theorem length_correct {α : Type} {s : SkewList α} (h : s.Valid) : s.len = s.toList.length := by
  rcases s with ⟨n, ts⟩
  obtain ⟨hs, -, hlen⟩ := h
  simp only [toList_mk] at *
  subst hlen
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [shaped_length (hs p (by simp)), ih (fun q hq => hs q (by simp [hq]))]

/-! ## Canonical form -/

def consSizes : List Nat → List Nat
  | w1 :: w2 :: rest => if w1 = w2 then (1 + w1 + w2) :: rest else 1 :: w1 :: w2 :: rest
  | ws => 1 :: ws

theorem consTrees_sizes {α : Type} (x : α) (ts : List (Nat × Tree α)) :
    (consTrees x ts).map Prod.fst = consSizes (ts.map Prod.fst) := by
  match ts with
  | [] => rfl
  | [_] => rfl
  | (w1, _) :: (w2, _) :: _ => by_cases h : w1 = w2 <;> simp [consTrees, consSizes, h]

theorem consSizes_tlTrees {α : Type} (ts : List (Nat × Tree α)) (hne : ts ≠ [])
    (hs : ∀ p ∈ ts, p.2.Shaped p.1) (hspine : SpineOk (ts.map Prod.fst)) :
    consSizes ((tlTrees ts).map Prod.fst) = ts.map Prod.fst := by
  match ts, hne, hs, hspine with
  | (w, leaf _) :: rest, _, hs, hspine =>
    have hw : w = 1 := shaped_leaf.mp (hs _ List.mem_cons_self)
    subst hw
    match rest, hspine with
    | [], _ => rfl
    | [_], _ => rfl
    | (w2, _) :: (w3, _) :: _, hspine =>
      simp only [List.map, SpineOk, Ascending] at hspine
      simp [tlTrees, consSizes, show w2 ≠ w3 by omega]
  | (w, node _ _ _) :: rest, _, hs, _ =>
    have hn := hs _ List.mem_cons_self
    simp only [shaped_node] at hn
    simp [tlTrees, consSizes]; omega

theorem trees_nil_of_len_zero {α : Type} {s : SkewList α} (h : s.Valid) (h0 : s.len = 0) :
    s.trees = [] := by
  obtain ⟨hs, _, hlen⟩ := h
  cases hts : s.trees with
  | nil => rfl
  | cons p rest =>
    rw [hts] at hs hlen
    have := shaped_pos (hs p (by simp))
    simp at hlen; omega

theorem canonical_unique {α : Type} :
    ∀ (n : Nat) {s1 s2 : SkewList α}, s1.Valid → s2.Valid → s1.len = n → s2.len = n →
      s1.trees.map Prod.fst = s2.trees.map Prod.fst
  | 0, s1, s2, h1, h2, e1, e2 => by
    rw [trees_nil_of_len_zero h1 e1, trees_nil_of_len_zero h2 e2]
  | n + 1, ⟨n1, ts1⟩, ⟨n2, ts2⟩, h1, h2, e1, e2 => by
    simp only at e1 e2
    subst e1 e2
    have hne1 : ts1 ≠ [] := fun h => by simp [h, Valid] at h1
    have hne2 : ts2 ≠ [] := fun h => by simp [h, Valid] at h2
    have t1 : (⟨n + 1, ts1⟩ : SkewList α).tl = .ok ⟨n, tlTrees ts1⟩ := by
      cases ts1 with | nil => exact absurd rfl hne1 | cons _ _ => rfl
    have t2 : (⟨n + 1, ts2⟩ : SkewList α).tl = .ok ⟨n, tlTrees ts2⟩ := by
      cases ts2 with | nil => exact absurd rfl hne2 | cons _ _ => rfl
    have ih := canonical_unique n (tl_valid h1 t1) (tl_valid h2 t2) rfl rfl
    simp only at ih
    rw [← consSizes_tlTrees ts1 hne1 h1.1 h1.2.1, ← consSizes_tlTrees ts2 hne2 h2.1 h2.2.1, ih]

theorem trees_eq_of_toList {α : Type} :
    ∀ {ts1 ts2 : List (Nat × Tree α)}, ts1.map Prod.fst = ts2.map Prod.fst →
      (∀ p ∈ ts1, p.2.Shaped p.1) → (∀ p ∈ ts2, p.2.Shaped p.1) →
      ts1.flatMap (fun p => p.2.toList) = ts2.flatMap (fun p => p.2.toList) → ts1 = ts2
  | [], [], _, _, _, _ => rfl
  | (w1, t1) :: r1, (w2, t2) :: r2, hsz, hs1, hs2, h => by
    simp only [List.map, List.cons.injEq] at hsz
    obtain ⟨rfl, hsz⟩ := hsz
    have a1 := hs1 (w1, t1) (by simp)
    have a2 := hs2 (w1, t2) (by simp)
    simp only [List.flatMap_cons] at h
    have hlen : t1.toList.length = t2.toList.length := by
      rw [shaped_length a1, shaped_length a2]
    obtain ⟨ht, hr⟩ := List.append_inj h hlen
    have e := shaped_inj a1 a2 ht
    simp only at e
    subst e
    rw [trees_eq_of_toList hsz (fun p hp => hs1 p (by simp [hp])) (fun p hp => hs2 p (by simp [hp])) hr]

theorem eq_iff_toList_eq {α : Type} {s1 s2 : SkewList α} (h1 : s1.Valid) (h2 : s2.Valid) :
    s1 = s2 ↔ s1.toList = s2.toList := by
  constructor
  · intro h; rw [h]
  · intro h
    have hl : s1.len = s2.len := by rw [length_correct h1, length_correct h2, h]
    have hsz := canonical_unique s2.len h1 h2 hl rfl
    rcases s1 with ⟨n1, ts1⟩
    rcases s2 with ⟨n2, ts2⟩
    simp only at hl hsz
    simp only [toList_mk] at h
    rw [hl, trees_eq_of_toList hsz h1.1 h2.1 h]

end SkewList

end SkewModel
