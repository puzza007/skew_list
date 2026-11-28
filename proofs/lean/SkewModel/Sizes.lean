module

public import SkewModel.Ops

@[expose] public section

namespace SkewModel

/-- A skew size: `2^(k+1) - 1` for some `k`. -/
def SkewSize (w : Nat) : Prop := ∃ k, w + 1 = 2 ^ (k + 1)

namespace Tree

theorem shaped_leaf {α : Type} {w : Nat} {x : α} : Shaped w (leaf x) ↔ w = 1 := by
  cases w with
  | zero => simp [Shaped]
  | succ n => cases n <;> simp [Shaped]

theorem shaped_node {α : Type} {w : Nat} {x : α} {l r : Tree α} :
    Shaped w (node x l r) ↔ w ≥ 3 ∧ w % 2 = 1 ∧ Shaped (w / 2) l ∧ Shaped (w / 2) r := by
  cases w with
  | zero => simp [Shaped]
  | succ n => cases n <;> simp [Shaped]

theorem shaped_pos {α : Type} {w : Nat} {t : Tree α} (h : Shaped w t) : 1 ≤ w := by
  cases t with
  | leaf => rw [shaped_leaf] at h; omega
  | node => rw [shaped_node] at h; omega

theorem shaped_skewSize {α : Type} : ∀ {w : Nat} {t : Tree α}, Shaped w t → SkewSize w
  | w, leaf _, h => ⟨0, by rw [shaped_leaf] at h; subst h; rfl⟩
  | w, node _ l _, h => by
    rw [shaped_node] at h
    obtain ⟨h3, hodd, hl, _⟩ := h
    obtain ⟨k, hk⟩ := shaped_skewSize hl
    exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

theorem shaped_length {α : Type} : ∀ {w : Nat} {t : Tree α}, Shaped w t → t.toList.length = w
  | w, leaf _, h => by rw [shaped_leaf] at h; simp [toList, h]
  | w, node _ l r, h => by
    rw [shaped_node] at h
    obtain ⟨_, _, hl, hr⟩ := h
    simp [toList, shaped_length hl, shaped_length hr]; omega

theorem shaped_inj {α : Type} : ∀ {w : Nat} {t1 t2 : Tree α},
    Shaped w t1 → Shaped w t2 → t1.toList = t2.toList → t1 = t2
  | w, leaf a, leaf b, _, _, h => by simp [toList] at h; simp [h]
  | w, leaf _, node _ _ _, h1, h2, _ => by
    rw [shaped_leaf] at h1; rw [shaped_node] at h2; omega
  | w, node _ _ _, leaf _, h1, h2, _ => by
    rw [shaped_node] at h1; rw [shaped_leaf] at h2; omega
  | w, node a l1 r1, node b l2 r2, h1, h2, h => by
    rw [shaped_node] at h1 h2
    obtain ⟨_, _, hl1, hr1⟩ := h1
    obtain ⟨_, _, hl2, hr2⟩ := h2
    simp only [toList, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hlen : l1.toList.length = l2.toList.length := by
      rw [shaped_length hl1, shaped_length hl2]
    obtain ⟨hl, hr⟩ := List.append_inj h hlen
    rw [shaped_inj hl1 hl2 hl, shaped_inj hr1 hr2 hr]

end Tree

theorem skewSize_next {a b : Nat} (ha : SkewSize a) (hb : SkewSize b) (h : a < b) :
    2 * a + 1 ≤ b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hij : i < j := by
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact hlt
    · have : 2 ^ (j + 1) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have : 2 ^ (i + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ] at this
  omega

end SkewModel
