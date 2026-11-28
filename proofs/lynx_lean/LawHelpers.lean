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

theorem ascending_encode :
    ∀ (ts : List (Nat × Tree Lynx.Term)), ts ≠ [] → (∀ p ∈ ts, p.2.Shaped p.1) →
      SkewList.Ascending (ts.map Prod.fst) →
      Erlang.skew_list_laws.«ascending/1» (encodeSpine ts) = .ok (.atom "true")
  | [(w, t)], _, hs, _ => by
    simp [Erlang.skew_list_laws.«ascending/1», encodeSpine, tree_ok_encode t w (hs (w, t) (by simp))]
  | (w1, t1) :: (w2, t2) :: rest, _, hs, hasc => by
    simp only [List.map, SkewList.Ascending] at hasc
    obtain ⟨hlt, hasc⟩ := hasc
    have ih := ascending_encode ((w2, t2) :: rest) (by simp) (fun p hp => hs p (by simp [hp])) hasc
    rw [Erlang.skew_list_laws.«ascending/1».eq_def]
    simp only [encodeSpine] at ih ⊢
    simp [Lynx.Except.andAlso_eq_true, tree_ok_encode t1 w1 (hs (w1, t1) (by simp)), ih,
      Erlang.erlang.«is_integer/1», show (w1 : Int) < w2 by omega]

theorem spine_ok_encode (ts : List (Nat × Tree Lynx.Term)) (hs : ∀ p ∈ ts, p.2.Shaped p.1)
    (hspine : SkewList.SpineOk (ts.map Prod.fst)) :
    Erlang.skew_list_laws.«spine_ok/1» (encodeSpine ts) = .ok (.atom "true") := by
  match ts, hs, hspine with
  | [], _, _ => simp [Erlang.skew_list_laws.«spine_ok/1», encodeSpine]
  | [(w, t)], hs, _ =>
    simp [Erlang.skew_list_laws.«spine_ok/1», encodeSpine, tree_ok_encode t w (hs (w, t) (by simp))]
  | (w1, t1) :: (w2, t2) :: rest, hs, hspine =>
    simp only [List.map, SkewList.SpineOk] at hspine
    obtain ⟨hle, hasc⟩ := hspine
    have ha := ascending_encode ((w2, t2) :: rest) (by simp) (fun p hp => hs p (by simp [hp])) hasc
    rw [Erlang.skew_list_laws.«spine_ok/1».eq_def]
    simp only [encodeSpine] at ha ⊢
    simp [Lynx.Except.andAlso_eq_true, tree_ok_encode t1 w1 (hs (w1, t1) (by simp)), ha,
      Erlang.erlang.«is_integer/1», show (w1 : Int) ≤ w2 by omega]

theorem is_valid_encode (m : SkewList Lynx.Term) (h : m.Valid) :
    Erlang.skew_list_laws.«is_valid/1» (encode m) = .ok (.atom "true") := by
  obtain ⟨hs, hspine, hlen⟩ := h
  simp [Erlang.skew_list_laws.«is_valid/1», encode, Lynx.Except.guard, Lynx.Except.tryWith,
    Erlang.erlang.«and/2», spine_ok_encode _ hs hspine, sum_sizes_encode, hlen, bind, Except.bind]

theorem guard_true {g : Except Lynx.Exception Lynx.Term}
    {body : Unit → Except Lynx.Exception Lynx.Term}
    (h : Lynx.Except.guard g body (fun _ => pure (.atom "false")) = .ok (.atom "true")) :
    g = .ok (.atom "true") ∧ body () = .ok (.atom "true") := by
  simp only [Lynx.Except.guard, Lynx.Except.tryWith] at h
  cases g with
  | error e => cases e <;> simp_all [pure, Except.pure]
  | ok v =>
    simp only at h
    split at h
    · exact ⟨rfl, h⟩
    · simp [pure, Except.pure] at h

theorem tree_ok_sound : ∀ (n : Nat) (w : Int) (v : Lynx.Term), w.toNat < n →
    Erlang.skew_list_laws.«tree_ok/2» (.integer w) v = .ok (.atom "true") →
    1 ≤ w ∧ ∃ t : Tree Lynx.Term, t.Shaped w.toNat ∧ v = encodeTree t
  | 0, _, _, hn, _ => by omega
  | n + 1, w, v, hn, h => by
    rw [Erlang.skew_list_laws.«tree_ok/2».eq_def] at h
    split at h
    · rename_i heq
      simp only [Prod.mk.injEq, Lynx.Term.integer.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨by omega, .leaf _, by simp [Tree.shaped_leaf], rfl⟩
    · simp only at h
      split at h
      · rename_i a vx vl vr hwa
        injection hwa with hwa
        subst hwa
        obtain ⟨hg, hb⟩ := guard_true h
        simp [Lynx.Except.tryWith, Erlang.erlang.«and/2», bind, Except.bind] at hg
        have hg' : 3 ≤ w ∧ w.tmod 2 = 1 := by
          by_cases c1 : 3 ≤ w <;> by_cases c2 : w.tmod 2 = 1 <;>
            simp (config := { decide := true }) [c1, c2] at hg ⊢ <;> exact ⟨c1, c2⟩
        obtain ⟨h3, hodd⟩ := hg'
        have h0 : (0 : Int) ≤ w := by omega
        rw [Int.tmod_eq_emod_of_nonneg h0] at hodd
        simp only [Erlang.erlang.«div/2_nonneg» w 2 h0 (by decide), Int.tdiv_eq_ediv_of_nonneg h0,
          bind, Except.bind] at hb
        rw [Lynx.Except.andAlso_eq_true] at hb
        obtain ⟨hlt, hrt⟩ := hb
        obtain ⟨_, tl, hsl, rfl⟩ := tree_ok_sound n (w / 2) vl (by omega) hlt
        obtain ⟨_, tr, hsr, rfl⟩ := tree_ok_sound n (w / 2) vr (by omega) hrt
        refine ⟨by omega, .node vx tl tr, ?_, rfl⟩
        rw [Tree.shaped_node]
        have e : (w / 2).toNat = w.toNat / 2 := by omega
        rw [e] at hsl hsr
        exact ⟨by omega, by omega, hsl, hsr⟩
      · simp [pure, Except.pure] at h

theorem tree_ok_pair {vw v : Lynx.Term}
    (h : Erlang.skew_list_laws.«tree_ok/2» vw v = .ok (.atom "true")) :
    ∃ (w : Nat) (t : Tree Lynx.Term), vw = .integer w ∧ t.Shaped w ∧ v = encodeTree t := by
  cases vw with
  | integer w =>
    obtain ⟨h1, t, hs, rfl⟩ := tree_ok_sound (w.toNat + 1) w v (by omega) h
    exact ⟨w.toNat, t, by congr 1; omega, hs, rfl⟩
  | _ => simp [Erlang.skew_list_laws.«tree_ok/2»] at h

theorem ascending_sound : ∀ (v : Lynx.Term),
    Erlang.skew_list_laws.«ascending/1» v = .ok (.atom "true") →
    ∃ ts : List (Nat × Tree Lynx.Term), ts ≠ [] ∧ v = encodeSpine ts ∧
      (∀ p ∈ ts, p.2.Shaped p.1) ∧ SkewList.Ascending (ts.map Prod.fst) := by
  intro v
  induction v with
  | cons x xs _ ih =>
    intro h
    rw [Erlang.skew_list_laws.«ascending/1».eq_def] at h
    split at h
    · rename_i vw vt heq
      cases heq
      obtain ⟨w, t, rfl, hs, rfl⟩ := tree_ok_pair h
      exact ⟨[(w, t)], by simp, rfl, by simpa using hs, trivial⟩
    · rename_i vw1 vt1 vw2 vt2 vrest heq
      cases heq
      simp only [Lynx.Except.andAlso_eq_true] at h
      obtain ⟨h1, hint, hlt, hasc⟩ := h
      obtain ⟨w1, t1, rfl, hs1, rfl⟩ := tree_ok_pair h1
      obtain ⟨ts, hne, hts, hss, hascs⟩ := ih hasc
      cases ts with
      | nil => exact absurd rfl hne
      | cons p rest =>
        rcases p with ⟨w2, t2⟩
        simp only [encodeSpine, Lynx.Term.cons.injEq, Lynx.Term.tuple.injEq] at hts
        obtain ⟨hpair, rfl⟩ := hts
        injection hpair with hpair
        simp only [List.toArray, Array.mk.injEq, List.cons.injEq] at hpair
        obtain ⟨rfl, rfl, -⟩ := hpair
        simp at hlt
        refine ⟨(w1, t1) :: (w2, t2) :: rest, by simp, rfl, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with hp | hp
          · rw [hp]; exact hs1
          · exact hss p (by simpa using hp)
        · exact ⟨by omega, hascs⟩
    · simp at h
  | _ => intro h; simp [Erlang.skew_list_laws.«ascending/1»] at h

theorem spine_ok_sound (v : Lynx.Term)
    (h : Erlang.skew_list_laws.«spine_ok/1» v = .ok (.atom "true")) :
    ∃ ts : List (Nat × Tree Lynx.Term), v = encodeSpine ts ∧
      (∀ p ∈ ts, p.2.Shaped p.1) ∧ SkewList.SpineOk (ts.map Prod.fst) := by
  rw [Erlang.skew_list_laws.«spine_ok/1».eq_def] at h
  split at h
  · exact ⟨[], rfl, by simp, trivial⟩
  · obtain ⟨w, t, rfl, hs, rfl⟩ := tree_ok_pair h
    exact ⟨[(w, t)], rfl, by simpa using hs, trivial⟩
  · rename_i vw1 vt1 vw2 vt2 vrest
    simp only [Lynx.Except.andAlso_eq_true] at h
    obtain ⟨h1, hint, hle, hasc⟩ := h
    obtain ⟨w1, t1, rfl, hs1, rfl⟩ := tree_ok_pair h1
    obtain ⟨ts, hne, hts, hss, hascs⟩ := ascending_sound _ hasc
    cases ts with
    | nil => exact absurd rfl hne
    | cons p rest =>
      rcases p with ⟨w2, t2⟩
      simp only [encodeSpine, Lynx.Term.cons.injEq, Lynx.Term.tuple.injEq] at hts
      obtain ⟨hpair, hrest⟩ := hts
      injection hpair with hpair
      simp only [List.toArray, Array.mk.injEq, List.cons.injEq] at hpair
      obtain ⟨rfl, rfl, -⟩ := hpair
      subst hrest
      simp at hle
      refine ⟨(w1, t1) :: (w2, t2) :: rest, rfl, ?_, ⟨by omega, hascs⟩⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with hp | hp
      · rw [hp]; exact hs1
      · exact hss p (by simpa using hp)
  · simp at h

theorem is_valid_sound (v : Lynx.Term)
    (h : Erlang.skew_list_laws.«is_valid/1» v = .ok (.atom "true")) :
    ∃ m : SkewList Lynx.Term, m.Valid ∧ v = encode m := by
  simp only [Erlang.skew_list_laws.«is_valid/1»] at h
  split at h
  · rename_i len trees
    obtain ⟨hg, hb⟩ := guard_true h
    simp only [Lynx.Except.andAlso_eq_true] at hb
    obtain ⟨hsp, hsum⟩ := hb
    obtain ⟨ts, rfl, hs, hspine⟩ := spine_ok_sound _ hsp
    rw [sum_sizes_encode] at hsum
    simp at hsum hg
    have h0 : 0 ≤ len := by
      by_cases c : 0 ≤ len
      · exact c
      · simp [c, Erlang.erlang.«and/2»] at hg
    refine ⟨⟨len.toNat, ts⟩, ⟨hs, hspine, by simp; omega⟩, ?_⟩
    simp [encode]; omega
  · simp at h

theorem is_proper_sound : ∀ (l : Lynx.Term),
    Erlang.skew_list_laws.«is_proper/1» l = .ok (.atom "true") → ∃ xs, l = encodeList xs := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons x xs _ ih =>
    intro h
    rw [Erlang.skew_list_laws.«is_proper/1».eq_def] at h
    obtain ⟨ys, rfl⟩ := ih h
    exact ⟨x :: ys, rfl⟩
  | _ => intro h; simp [Erlang.skew_list_laws.«is_proper/1»] at h

theorem valid_in_range_sound (n v : Lynx.Term)
    (h : Erlang.skew_list_laws.«valid_in_range/2» n v = .ok (.atom "true")) :
    ∃ (k : Int) (m : SkewList Lynx.Term), n = .integer k ∧ m.Valid ∧ v = encode m ∧ 1 ≤ k ∧ k ≤ m.len := by
  simp only [Erlang.skew_list_laws.«valid_in_range/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hv, hint, hge, hle⟩ := h
  obtain ⟨m, hm, rfl⟩ := is_valid_sound _ hv
  cases n with
  | integer k =>
    simp [Erlang.skew_list.«length/1», encode, bind, Except.bind] at hge hle
    exact ⟨k, m, rfl, hm, rfl, hge, hle⟩
  | _ => simp [Erlang.erlang.«is_integer/1»] at hint

theorem valid_in_range0_sound (n v : Lynx.Term)
    (h : Erlang.skew_list_laws.«valid_in_range0/2» n v = .ok (.atom "true")) :
    ∃ (k : Int) (m : SkewList Lynx.Term), n = .integer k ∧ m.Valid ∧ v = encode m ∧ 0 ≤ k ∧ k ≤ m.len := by
  simp only [Erlang.skew_list_laws.«valid_in_range0/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hv, hint, hge, hle⟩ := h
  obtain ⟨m, hm, rfl⟩ := is_valid_sound _ hv
  cases n with
  | integer k =>
    simp [Erlang.skew_list.«length/1», encode, bind, Except.bind] at hge hle
    exact ⟨k, m, rfl, hm, rfl, hge, hle⟩
  | _ => simp [Erlang.erlang.«is_integer/1»] at hint

end SkewProofs
