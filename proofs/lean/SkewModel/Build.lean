module

public import SkewModel.Tier4

@[expose] public section

namespace SkewModel

/-! ## The index builder

`skew_list:build/2` and `build_rev/2` make the canonical skew list of `n`
elements in one pass: compute the canonical spine sizes greedily, then fill
each complete tree in preorder from the list. The model takes the elements as
a function from positions. -/

namespace Tree

/-- The complete tree of size `w` holding positions `i, i+1, …` in preorder,
as `skew_list:fill_tree/2`. -/
def fillTree {α : Type} (get : Nat → α) (w i : Nat) : Tree α :=
  if w ≤ 1 then .leaf (get i) else .node (get i) (fillTree get (w / 2) (i + 1)) (fillTree get (w / 2) (i + 1 + w / 2))
termination_by w
decreasing_by all_goals omega

theorem fillTree_spec {α : Type} (get : Nat → α) (w i : Nat) (hp : Perfect w) :
    (fillTree get w i).Shaped w ∧ (fillTree get w i).toList = (List.range' i w).map get := by
  have h1 := perfect_pos hp
  by_cases hw : w ≤ 1
  · have : w = 1 := by omega
    subst this
    rw [fillTree, ite_eq_left (Nat.le_refl 1)]
    exact ⟨by simp [Shaped], rfl⟩
  · rw [fillTree, ite_eq_right hw]
    have hh := perfect_half hp (by omega)
    have hodd := perfect_odd hp
    obtain ⟨sl, tl⟩ := fillTree_spec get (w / 2) (i + 1) hh
    obtain ⟨sr, tr⟩ := fillTree_spec get (w / 2) (i + 1 + w / 2) hh
    refine ⟨by rw [shaped_node]; exact ⟨by omega, hodd, sl, sr⟩, ?_⟩
    simp only [toList, tl, tr, ← List.map_append]
    have hw' : w = (w / 2 + w / 2) + 1 := by omega
    conv => rhs; rw [hw', List.range'_succ]
    simp
termination_by w
decreasing_by all_goals omega

theorem fillTree_one {α : Type} (get : Nat → α) (i : Nat) : fillTree get 1 i = .leaf (get i) := by
  rw [fillTree, ite_eq_left (Nat.le_refl 1)]

theorem fillTree_big {α : Type} (get : Nat → α) (w i : Nat) (h : 1 < w) :
    fillTree get w i = .node (get i) (fillTree get (w / 2) (i + 1)) (fillTree get (w / 2) (i + 1 + w / 2)) := by
  rw [fillTree, ite_eq_right (by omega)]

theorem fillTree_three {α : Type} (get : Nat → α) (i : Nat) :
    fillTree get 3 i = .node (get i) (.leaf (get (i + 1))) (.leaf (get (i + 2))) := by
  rw [fillTree_big get 3 i (by decide)]
  simp only [show (3 : Nat) / 2 = 1 from rfl, fillTree_one]

theorem fillTree_seven {α : Type} (get : Nat → α) (i : Nat) :
    fillTree get 7 i = .node (get i)
      (.node (get (i + 1)) (.leaf (get (i + 2))) (.leaf (get (i + 3))))
      (.node (get (i + 4)) (.leaf (get (i + 5))) (.leaf (get (i + 6)))) := by
  rw [fillTree_big get 7 i (by decide)]
  simp only [show (7 : Nat) / 2 = 3 from rfl, fillTree_three]

theorem fillTree_fifteen {α : Type} (get : Nat → α) (i : Nat) :
    fillTree get 15 i = .node (get i)
      (.node (get (i + 1))
        (.node (get (i + 2)) (.leaf (get (i + 3))) (.leaf (get (i + 4))))
        (.node (get (i + 5)) (.leaf (get (i + 6))) (.leaf (get (i + 7)))))
      (.node (get (i + 8))
        (.node (get (i + 9)) (.leaf (get (i + 10))) (.leaf (get (i + 11))))
        (.node (get (i + 12)) (.leaf (get (i + 13))) (.leaf (get (i + 14))))) := by
  rw [fillTree_big get 15 i (by decide)]
  simp only [show (15 : Nat) / 2 = 7 from rfl, fillTree_seven]

/-- A filled tree depends only on the `w` positions it reads. -/
theorem fillTree_shift {α : Type} (f g : Nat → α) (w i j : Nat) (hp : Perfect w)
    (h : ∀ k < w, f (i + k) = g (j + k)) : fillTree f w i = fillTree g w j := by
  have h1 := perfect_pos hp
  by_cases hw : w = 1
  · subst hw
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [fillTree_one, fillTree_one, h0]
  · have hh := perfect_half hp (by omega)
    have hodd := perfect_odd hp
    rw [fillTree_big f w i (by omega), fillTree_big g w j (by omega)]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, fillTree_shift f g (w / 2) (i + 1) (j + 1) hh (fun k hk => by
        have := h (1 + k) (by omega); rw [← Nat.add_assoc, ← Nat.add_assoc] at this; exact this),
      fillTree_shift f g (w / 2) (i + 1 + w / 2) (j + 1 + w / 2) hh (fun k hk => by
        have := h (1 + w / 2 + k) (by omega)
        rw [show i + (1 + w / 2 + k) = i + 1 + w / 2 + k by omega,
          show j + (1 + w / 2 + k) = j + 1 + w / 2 + k by omega] at this
        exact this)]
termination_by w
decreasing_by all_goals omega

end Tree

theorem range'_append_one (s m n : Nat) : List.range' s m ++ List.range' (s + m) n = List.range' s (m + n) := by
  simp

/-- Fills a spine of complete trees from consecutive positions, as
`skew_list:fill_spine/2`. -/
def fillSpine {α : Type} (get : Nat → α) : List Nat → Nat → List (Nat × Tree α)
  | [], _ => []
  | w :: ws, i => (w, Tree.fillTree get w i) :: fillSpine get ws (i + w)

theorem fillSpine_spec {α : Type} (get : Nat → α) :
    ∀ (ws : List Nat) (i : Nat), (∀ w ∈ ws, Perfect w) →
      (fillSpine get ws i).map Prod.fst = ws ∧ (∀ p ∈ fillSpine get ws i, p.2.Shaped p.1) ∧
        (fillSpine get ws i).flatMap (fun p => p.2.toList) = (List.range' i ws.sum).map get
  | [], i, _ => by simp [fillSpine]
  | w :: ws, i, hp => by
    obtain ⟨st, tt⟩ := Tree.fillTree_spec get w i (hp w (by simp))
    obtain ⟨i1, i2, i3⟩ := fillSpine_spec get ws (i + w) (fun v hv => hp v (by simp [hv]))
    refine ⟨by simp [fillSpine, i1], ?_, ?_⟩
    · intro p hp'
      simp only [fillSpine, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact st
      · exact i2 p hp'
    · simp only [fillSpine, List.flatMap_cons, tt, i3, ← List.map_append, List.sum_cons, range'_append_one]

/-- A filled spine depends only on the positions it reads. -/
theorem fillSpine_shift {α : Type} (f g : Nat → α) :
    ∀ (ws : List Nat) (i j : Nat), (∀ w ∈ ws, Perfect w) → (∀ k < ws.sum, f (i + k) = g (j + k)) →
      fillSpine f ws i = fillSpine g ws j
  | [], _, _, _, _ => rfl
  | w :: ws, i, j, hp, h => by
    simp only [List.sum_cons] at h
    simp only [fillSpine]
    rw [Tree.fillTree_shift f g w i j (hp w (by simp)) (fun k hk => h k (by omega)),
      fillSpine_shift f g ws (i + w) (j + w) (fun v hv => hp v (by simp [hv])) (fun k hk => by
        have := h (w + k) (by omega); rw [← Nat.add_assoc, ← Nat.add_assoc] at this; exact this)]

/-- The canonical skew list of positions `1 … n`. -/
def SkewList.build {α : Type} (get : Nat → α) (n : Nat) : SkewList α := ⟨n, fillSpine get (sizes n) 1⟩

theorem SkewList.build_spec {α : Type} (get : Nat → α) (n : Nat) :
    (SkewList.build get n).Valid ∧ (SkewList.build get n).toList = (List.range' 1 n).map get := by
  obtain ⟨hp, hok, hsum⟩ := sizes_spec n
  obtain ⟨i1, i2, i3⟩ := fillSpine_spec get (sizes n) 1 hp
  refine ⟨⟨i2, by simp only [SkewList.build]; rw [i1]; exact hok, by simp only [SkewList.build]; rw [i1, hsum]⟩, ?_⟩
  simp only [SkewList.build, SkewList.toList, i3, hsum]

/-- Being valid with the same elements, the built list is `fromList` of them. -/
theorem SkewList.build_eq {α : Type} (get : Nat → α) (n : Nat) :
    SkewList.build get n = SkewList.fromList ((List.range' 1 n).map get) := by
  have hb := SkewList.build_spec get n
  rw [SkewList.eq_iff_toList_eq hb.1 (SkewList.fromList_valid _), SkewList.fromList_correct, hb.2]

/-- Positions `1 … n` of a list read forwards give the list. -/
theorem range_getD {α : Type} (xs : List α) (d : α) :
    (List.range' 1 xs.length).map (fun k => xs.getD (k - 1) d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range']
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp

/-- Read backwards, they give the reverse. -/
theorem range_getD_rev {α : Type} (xs : List α) (d : α) :
    (List.range' 1 xs.length).map (fun k => xs.getD (xs.length - k) d) = xs.reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < xs.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_reverse]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1; omega

end SkewModel
