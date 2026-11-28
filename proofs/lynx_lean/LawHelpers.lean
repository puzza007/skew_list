namespace SkewProofs

open SkewModel

/-! Lemmas about the translated trusted helpers in `skew_list_laws`:
`elements/1` and `is_valid/1`, stated over the encoding of model values. -/

theorem natCast_div2 (w : Nat) : ((w : Int) / 2) = ((w / 2 : Nat) : Int) := by omega

theorem elements_tree_encode :
    ∀ (t : Tree Lynx.Term) (w : Nat) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list_laws.«elements_tree/3» (.integer w) (encodeTree t) acc =
        .ok (encodeListOnto t.toList acc)
  | .leaf x, w, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    simp [Erlang.skew_list_laws.«elements_tree/3», encodeTree, encodeListOnto, Tree.toList]
  | .node x l r, w, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hw : (w : Int) ≠ 1 := by omega
    have hdiv := natCast_div2 w
    have il := elements_tree_encode l (w / 2)
    have ir := elements_tree_encode r (w / 2)
    rw [Erlang.skew_list_laws.«elements_tree/3».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), hdiv]
      simp only [bind, Except.bind, ir _ hr, il _ hl, pure, Except.pure]
      rw [Tree.toList, encodeListOnto, encodeListOnto_append]
    · rename_i _ hall
      exact (hall _ _ _ rfl).elim

abbrev flat (ts : List (Nat × Tree Lynx.Term)) : List Lynx.Term := ts.flatMap (fun p => p.2.toList)

theorem elements_spine_encode :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list_laws.«elements_spine/2» (encodeSpine ts) acc = .ok (encodeListOnto (flat ts) acc)
  | [], acc, _ => by simp [Erlang.skew_list_laws.«elements_spine/2», encodeSpine, encodeListOnto]
  | (w, t) :: rest, acc, hs => by
    have ih := elements_spine_encode rest acc (fun p hp => hs p (by simp [hp]))
    have ht := elements_tree_encode t w (encodeListOnto (flat rest) acc) (hs (w, t) (by simp))
    rw [Erlang.skew_list_laws.«elements_spine/2».eq_def]
    simp only [encodeSpine]
    rw [ih]
    simp only [bind, Except.bind, ht, flat, List.flatMap_cons, encodeListOnto_append]

theorem elements_encode (m : SkewList Lynx.Term) (hs : ∀ p ∈ m.trees, p.2.Shaped p.1) :
    Erlang.skew_list_laws.«elements/1» (encode m) = .ok (encodeList m.toList) := by
  simp only [Erlang.skew_list_laws.«elements/1», encode]
  rw [elements_spine_encode _ _ hs]
  rfl

theorem sum_sizes_encode : ∀ (ts : List (Nat × Tree Lynx.Term)),
    Erlang.skew_list_laws.«sum_sizes/1» (encodeSpine ts) = .ok (.integer ((ts.map Prod.fst).sum : Nat))
  | [] => by simp [Erlang.skew_list_laws.«sum_sizes/1», encodeSpine]
  | (w, t) :: rest => by
    rw [Erlang.skew_list_laws.«sum_sizes/1».eq_def]
    simp only [encodeSpine]
    rw [sum_sizes_encode rest]
    simp [bind, Except.bind]

theorem tree_ok_encode :
    ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
      Erlang.skew_list_laws.«tree_ok/2» (.integer w) (encodeTree t) = .ok (.atom "true")
  | .leaf x, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    simp [Erlang.skew_list_laws.«tree_ok/2»]
  | .node x l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have hdiv := natCast_div2 w
    have il := tree_ok_encode l (w / 2) hl
    have ir := tree_ok_encode r (w / 2) hr
    rw [Erlang.skew_list_laws.«tree_ok/2».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · have h0 : (0 : Int) ≤ w := by omega
      have hrem : (w : Int) % 2 = 1 := by omega
      split
      · rename_i a vx vl vr hwa htup
        injection hwa with hwa
        subst hwa
        cases htup
        rw [Erlang.erlang.«rem/2_nonneg» _ _ h0 (by decide), Erlang.erlang.«div/2_nonneg» _ _ h0 (by decide), hdiv]
        simp [Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2», hrem, il, ir,
          show (3 : Int) ≤ w by omega, bind, Except.bind]
        rw [hdiv]; exact ⟨il, ir⟩
      · rename_i hall
        exact (hall _ _ _ _ rfl rfl).elim

end SkewProofs
