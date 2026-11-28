namespace SkewProofs

open SkewModel

/-! Tier 4 refinements and oracle links. -/

/-- An Erlang pair `{X, Y}`. -/
abbrev pairT (x y : Lynx.Term) : Lynx.Term := .tuple #[x, y]

/-! ### zip -/

theorem zip_tree_big (w : Int) (hw : w ≠ 1) (x l1 r1 y l2 r2 : Lynx.Term) :
    Erlang.skew_list.«zip_tree/3» (.integer w) (.tuple #[x, l1, r1]) (.tuple #[y, l2, r2]) =
      (do
        let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let a ← Erlang.skew_list.«zip_tree/3» h l1 l2
        let h' ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let b ← Erlang.skew_list.«zip_tree/3» h' r1 r2
        pure (.tuple #[.tuple #[x, y], a, b])) := by
  rw [Erlang.skew_list.«zip_tree/3».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hw
  · rename_i h1 h2 _; cases h1; cases h2; rfl
  · rename_i _ hall; exact (hall _ _ _ _ _ _ rfl rfl).elim

theorem zip_tree_encode : ∀ (w : Nat) (a b : Tree Lynx.Term), a.Shaped w → b.Shaped w →
    Erlang.skew_list.«zip_tree/3» (.integer w) (encodeTree a) (encodeTree b) =
      .ok (encodeTree (Tree.zipWith pairT a b))
  | w, .leaf x, .leaf y, ha, _ => by
    rw [Tree.shaped_leaf] at ha; subst ha
    rw [Erlang.skew_list.«zip_tree/3».eq_def]
    simp [encodeTree, Tree.zipWith]
  | w, .node x l r, .node y l' r', ha, hb => by
    rw [Tree.shaped_node] at ha hb
    obtain ⟨h3, _, hl, hr⟩ := ha
    obtain ⟨_, _, hl', hr'⟩ := hb
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    simp only [encodeTree]
    rw [zip_tree_big w (by omega)]
    simp only [bind, Except.bind, hd, zip_tree_encode (w / 2) l l' hl hl', zip_tree_encode (w / 2) r r' hr hr']
    rfl
  | w, .leaf _, .node _ _ _, ha, hb => by
    rw [Tree.shaped_leaf] at ha; rw [Tree.shaped_node] at hb; omega
  | w, .node _ _ _, .leaf _, ha, hb => by
    rw [Tree.shaped_node] at ha; rw [Tree.shaped_leaf] at hb; omega

theorem zip_spine_encode : ∀ (as bs : List (Nat × Tree Lynx.Term)), as.map Prod.fst = bs.map Prod.fst →
    (∀ p ∈ as, p.2.Shaped p.1) → (∀ p ∈ bs, p.2.Shaped p.1) →
    Erlang.skew_list.«zip_spine/2» (encodeSpine as) (encodeSpine bs) =
      .ok (encodeSpine (SkewList.zipSpine pairT as bs))
  | [], [], _, _, _ => by rw [Erlang.skew_list.«zip_spine/2».eq_def]; rfl
  | (w, a) :: as, (w', b) :: bs, hsz, ha, hb => by
    simp only [List.map_cons, List.cons.injEq] at hsz
    obtain ⟨rfl, hsz⟩ := hsz
    rw [Erlang.skew_list.«zip_spine/2».eq_def]
    simp only [encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«=:=/2_integers», if_true,
      Lynx.Term.true, bind, Except.bind,
      zip_tree_encode w a b (ha (w, a) (by simp)) (hb (w, b) (by simp)),
      zip_spine_encode as bs hsz (fun p hp => ha p (by simp [hp])) (fun p hp => hb p (by simp [hp]))]
    rfl
  | [], _ :: _, hsz, _, _ => by simp at hsz
  | _ :: _, [], hsz, _, _ => by simp at hsz

theorem zip_refines (m1 m2 : SkewList Lynx.Term) (h1 : m1.Valid) (h2 : m2.Valid) :
    Erlang.skew_list.«zip/2» (encode m1) (encode m2) =
      if m1.len = m2.len then .ok (encode (SkewList.zipWith pairT m1 m2)) else .error fcError := by
  simp only [Erlang.skew_list.«zip/2», encode, Lynx.Except.guard, Lynx.Except.tryWith,
    Erlang.erlang.«=:=/2_integers»]
  by_cases hl : m1.len = m2.len
  · have hsz := SkewList.same_sizes h1 h2 hl
    simp only [show (m2.len : Int) = m1.len by omega, if_true, Lynx.Term.true, bind, Except.bind,
      zip_spine_encode m1.trees m2.trees hsz h1.1 h2.1, hl]
    rfl
  · simp [show ¬ ((m2.len : Int) = m1.len) by omega, hl, Lynx.Term.false]

theorem zip3_link : ∀ (xs ys : List Lynx.Term),
    Erlang.lists.«zip/3» (encodeList xs) (encodeList ys) (.atom "fail") =
      if xs.length = ys.length then .ok (encodeList (List.zipWith pairT xs ys)) else .error fcError
  | [], [] => by rw [Erlang.lists.«zip/3».eq_def]; rfl
  | [], _ :: _ => by rw [Erlang.lists.«zip/3».eq_def]; simp [encodeList, encodeListOnto]
  | _ :: _, [] => by rw [Erlang.lists.«zip/3».eq_def]; simp [encodeList, encodeListOnto]
  | x :: xs, y :: ys => by
    have ih := zip3_link xs ys
    simp only [encodeList] at ih
    rw [Erlang.lists.«zip/3».eq_def]
    simp only [encodeList, encodeListOnto, bind, Except.bind, ih, List.length_cons, List.zipWith_cons_cons]
    by_cases h : xs.length = ys.length
    · simp [h]
    · simp [h]

theorem zip_agrees (m1 m2 : SkewList Lynx.Term) (h1 : m1.Valid) (h2 : m2.Valid) :
    (m1.len = m2.len ∧ (SkewList.zipWith pairT m1 m2).Valid ∧
        Erlang.skew_list.«zip/2» (encode m1) (encode m2) = .ok (encode (SkewList.zipWith pairT m1 m2)) ∧
        Erlang.lists.«zip/2» (encodeList m1.toList) (encodeList m2.toList) =
          .ok (encodeList (SkewList.zipWith pairT m1 m2).toList)) ∨
      (Erlang.skew_list.«zip/2» (encode m1) (encode m2) = .error fcError ∧
        Erlang.lists.«zip/2» (encodeList m1.toList) (encodeList m2.toList) = .error fcError) := by
  have l1 := SkewList.length_correct h1
  have l2 := SkewList.length_correct h2
  rw [zip_refines m1 m2 h1 h2, Erlang.lists.«zip/2», zip3_link]
  by_cases hl : m1.len = m2.len
  · have hz := SkewList.zipWith_spec pairT h1 h2 hl
    left
    refine ⟨hl, hz.1, by simp [hl], ?_⟩
    rw [if_pos (by omega), hz.2]
  · right
    exact ⟨by simp [hl], by rw [if_neg (by omega)]⟩

end SkewProofs
