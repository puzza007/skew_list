namespace SkewProofs

open SkewModel

/-! Exact equality (`=:=`) of encoded skew lists reduces to exact equality of
their elements, position by position. -/

abbrev ExactEq (a b : Lynx.Term) : Prop := Lynx.Term.compareExact (Lynx.Term.fuel a b) a b = .eq

theorem then_eq_iff (a b : Ordering) : a.then b = .eq ↔ a = .eq ∧ b = .eq := by
  cases a <;> cases b <;> simp [Ordering.then]

theorem nil_cons_ne (x xs : Lynx.Term) : ¬ ExactEq .nil (.cons x xs) := by
  intro h
  have := Lynx.Term.compareExact_eq_symm h
  simp [ExactEq] at this

theorem cons_nil_ne (x xs : Lynx.Term) : ¬ ExactEq (.cons x xs) .nil := by
  simp [ExactEq]

theorem exactEq_cons (a as b bs : Lynx.Term) :
    ExactEq (.cons a as) (.cons b bs) ↔ ExactEq a b ∧ ExactEq as bs := by
  simp only [ExactEq, Lynx.Term.compareExact_cons, then_eq_iff]

/-- Pointwise exact equality of two lists of the same length. -/
def AllEq : List Lynx.Term → List Lynx.Term → Prop
  | [], [] => True
  | x :: xs, y :: ys => ExactEq x y ∧ AllEq xs ys
  | _, _ => False

theorem exactEq_encodeList : ∀ (l1 l2 : List Lynx.Term),
    ExactEq (encodeList l1) (encodeList l2) ↔ AllEq l1 l2
  | [], [] => by simp [ExactEq, encodeList, encodeListOnto, AllEq]
  | [], y :: ys => by
    simp only [encodeList, encodeListOnto, AllEq, iff_false]
    exact nil_cons_ne _ _
  | x :: xs, [] => by
    simp only [encodeList, encodeListOnto, AllEq, iff_false]
    exact cons_nil_ne _ _
  | x :: xs, y :: ys => by
    have ih := exactEq_encodeList xs ys
    simp only [encodeList] at ih
    simp only [encodeList, encodeListOnto, exactEq_cons, ih, AllEq]

theorem exactEq_tuple3 (a1 a2 a3 b1 b2 b3 : Lynx.Term) :
    ExactEq (.tuple #[a1, a2, a3]) (.tuple #[b1, b2, b3]) ↔
      ExactEq a1 b1 ∧ ExactEq a2 b2 ∧ ExactEq a3 b3 := by
  simp only [ExactEq, Lynx.Term.compareExact_tuple]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil, then_eq_iff, Ordering.then]
  cases Lynx.Term.compareExact (a1.fuel b1) a1 b1 <;> cases Lynx.Term.compareExact (a2.fuel b2) a2 b2 <;>
    cases Lynx.Term.compareExact (a3.fuel b3) a3 b3 <;> simp

theorem exactEq_tuple2 (a1 a2 b1 b2 : Lynx.Term) :
    ExactEq (.tuple #[a1, a2]) (.tuple #[b1, b2]) ↔ ExactEq a1 b1 ∧ ExactEq a2 b2 := by
  simp only [ExactEq, Lynx.Term.compareExact_tuple]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil, then_eq_iff, Ordering.then]
  cases Lynx.Term.compareExact (a1.fuel b1) a1 b1 <;> cases Lynx.Term.compareExact (a2.fuel b2) a2 b2 <;> simp

theorem exactEq_integer (a b : Int) : ExactEq (.integer a) (.integer b) ↔ a = b := by
  simp [ExactEq]

theorem allEq_length : ∀ {l1 l2 : List Lynx.Term}, AllEq l1 l2 → l1.length = l2.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [allEq_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem allEq_append : ∀ (a c : List Lynx.Term) (b d : List Lynx.Term), a.length = c.length →
    (AllEq (a ++ b) (c ++ d) ↔ AllEq a c ∧ AllEq b d)
  | [], [], b, d, _ => by simp [AllEq]
  | x :: a, y :: c, b, d, h => by
    simp only [List.cons_append, AllEq, allEq_append a c b d (by simpa using h), and_assoc]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem exactEq_encodeTree : ∀ (w : Nat) (t1 t2 : Tree Lynx.Term), t1.Shaped w → t2.Shaped w →
    (ExactEq (encodeTree t1) (encodeTree t2) ↔ AllEq t1.toList t2.toList)
  | w, .leaf x, .leaf y, _, _ => by simp [encodeTree, Tree.toList, AllEq]
  | w, .leaf _, .node _ _ _, h1, h2 => by
    rw [Tree.shaped_leaf] at h1; rw [Tree.shaped_node] at h2; omega
  | w, .node _ _ _, .leaf _, h1, h2 => by
    rw [Tree.shaped_node] at h1; rw [Tree.shaped_leaf] at h2; omega
  | w, .node x l1 r1, .node y l2 r2, h1, h2 => by
    rw [Tree.shaped_node] at h1 h2
    obtain ⟨_, _, hl1, hr1⟩ := h1
    obtain ⟨_, _, hl2, hr2⟩ := h2
    have hlen : l1.toList.length = l2.toList.length := by
      rw [Tree.shaped_length hl1, Tree.shaped_length hl2]
    simp only [encodeTree, exactEq_tuple3, Tree.toList, AllEq,
      exactEq_encodeTree (w / 2) l1 l2 hl1 hl2, exactEq_encodeTree (w / 2) r1 r2 hr1 hr2,
      allEq_append _ _ _ _ hlen]

theorem exactEq_encodeSpine : ∀ (ts1 ts2 : List (Nat × Tree Lynx.Term)),
    ts1.map Prod.fst = ts2.map Prod.fst → (∀ p ∈ ts1, p.2.Shaped p.1) → (∀ p ∈ ts2, p.2.Shaped p.1) →
    (ExactEq (encodeSpine ts1) (encodeSpine ts2) ↔ AllEq (flat ts1) (flat ts2))
  | [], [], _, _, _ => by simp [ExactEq, encodeSpine, flat, AllEq]
  | (w1, t1) :: r1, (w2, t2) :: r2, hsz, hs1, hs2 => by
    simp only [List.map, List.cons.injEq] at hsz
    obtain ⟨rfl, hsz⟩ := hsz
    have a1 := hs1 (w1, t1) (by simp)
    have a2 := hs2 (w1, t2) (by simp)
    have hlen : t1.toList.length = t2.toList.length := by
      rw [Tree.shaped_length a1, Tree.shaped_length a2]
    simp only [encodeSpine, exactEq_cons, exactEq_tuple2, exactEq_integer, true_and, flat,
      List.flatMap_cons]
    rw [allEq_append _ _ _ _ hlen, exactEq_encodeTree w1 t1 t2 a1 a2,
      exactEq_encodeSpine r1 r2 hsz (fun p hp => hs1 p (by simp [hp])) (fun p hp => hs2 p (by simp [hp]))]
  | [], _ :: _, hsz, _, _ => by simp at hsz
  | _ :: _, [], hsz, _, _ => by simp at hsz

theorem exactEq_encode (m1 m2 : SkewList Lynx.Term) (h1 : m1.Valid) (h2 : m2.Valid) :
    ExactEq (encode m1) (encode m2) ↔ ExactEq (encodeList m1.toList) (encodeList m2.toList) := by
  rw [exactEq_encodeList]
  simp only [encode, exactEq_tuple3]
  simp only [ExactEq, Lynx.Term.compareExact_self, true_and]
  rw [← ExactEq, exactEq_integer]
  constructor
  · rintro ⟨hl, hsp⟩
    have hsz := SkewList.canonical_unique m2.len h1 h2 (by omega) rfl
    rw [← ExactEq, exactEq_encodeSpine _ _ hsz h1.1 h2.1] at hsp
    exact hsp
  · intro h
    have hl : m1.len = m2.len := by
      rw [SkewList.length_correct h1, SkewList.length_correct h2]; exact allEq_length h
    have hsz := SkewList.canonical_unique m2.len h1 h2 hl rfl
    refine ⟨by omega, ?_⟩
    rw [← ExactEq, exactEq_encodeSpine _ _ hsz h1.1 h2.1]
    exact h

end SkewProofs
