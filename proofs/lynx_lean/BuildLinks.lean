namespace SkewProofs

open SkewModel

/-! The index builder, `skew_list:build/2` and `build_rev/2`. -/

/-- A list of sizes as Erlang integers. -/
def encodeIntList (ws : List Nat) : Lynx.Term := encodeList (ws.map fun (w : Nat) => Lynx.Term.integer (w : Int))

theorem encodeIntList_cons (w : Nat) (ws : List Nat) :
    encodeIntList (w :: ws) = .cons (.integer w) (encodeIntList ws) := rfl

/-- Peels position `j` off a suffix of the list. -/
theorem encodeList_drop (ys : List Lynx.Term) (j k : Nat) (hk : k = j + 1) (h : j < ys.length) :
    encodeList (ys.drop j) = .cons (ys.getD j .nil) (encodeList (ys.drop k)) := by
  subst hk
  rw [List.drop_eq_getElem_cons h, encodeList_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem encodeList_head (ys : List Lynx.Term) (h : 0 < ys.length) :
    encodeList ys = .cons (ys.getD 0 .nil) (encodeList (ys.drop 1)) := by
  simpa using encodeList_drop ys 0 1 rfl h

theorem getD_drop (ys : List Lynx.Term) (m k : Nat) : (ys.drop m).getD k .nil = ys.getD (m + k) .nil := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem top_size_encode (n w : Nat) :
    Erlang.skew_list.«top_size/2» (.integer n) (.integer w) = .ok (.integer (topSize n w)) := by
  rw [Erlang.skew_list.«top_size/2».eq_def]
  have hm : (2 : Int) * w + 1 = ((2 * w + 1 : Nat) : Int) := by omega
  simp only [Lynx.Except.guard, Lynx.Except.tryWith, bind, Except.bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«=</2_integers», hm]
  by_cases h : 2 * w + 1 ≤ n
  · rw [ite_eq_left (by omega), topSize, ite_eq_left h]
    simp only [Lynx.Term.true]
    exact top_size_encode n (2 * w + 1)
  · rw [ite_eq_right (by omega), topSize, ite_eq_right h]
    rfl
termination_by n - w
decreasing_by omega
theorem spine_sizes_zero (w acc : Lynx.Term) :
    Erlang.skew_list.«spine_sizes/3» (.integer 0) w acc = .ok acc := by
  rw [Erlang.skew_list.«spine_sizes/3».eq_def]; rfl

theorem spine_sizes_pos (n : Int) (hn : n ≠ 0) (w acc : Lynx.Term) :
    Erlang.skew_list.«spine_sizes/3» (.integer n) w acc =
      Lynx.Except.guard (Erlang.erlang.«=</2» w (.integer n))
        (fun _ => do
          let d ← Erlang.erlang.«-/2» (.integer n) w
          Erlang.skew_list.«spine_sizes/3» d w (.cons w acc))
        (fun _ => do
          let h ← Erlang.erlang.«div/2» w (.integer 2)
          Erlang.skew_list.«spine_sizes/3» (.integer n) h acc) := by
  rw [Erlang.skew_list.«spine_sizes/3».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hn
  · rfl

theorem spine_sizes_encode (n w : Nat) (acc : List Nat) (hw : n = 0 ∨ (Perfect w ∧ n < 2 * w + 1)) :
    Erlang.skew_list.«spine_sizes/3» (.integer n) (.integer w) (encodeIntList acc) =
      .ok (encodeIntList (greedy n w acc)) := by
  by_cases hn : n = 0
  · subst hn
    rw [greedy, ite_eq_left rfl]
    exact spine_sizes_zero _ _
  · obtain ⟨hp, hlt⟩ := hw.resolve_left hn
    have h1 := perfect_pos hp
    rw [spine_sizes_pos n (by omega)]
    simp only [Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«=</2_integers»]
    by_cases hle : w ≤ n
    · rw [ite_eq_left (by omega)]
      have hsub : (n : Int) - w = ((n - w : Nat) : Int) := by omega
      simp only [Lynx.Term.true, bind, Except.bind, Erlang.erlang.«-/2_integers», hsub]
      rw [show Lynx.Term.cons (Lynx.Term.integer ↑w) (encodeIntList acc) = encodeIntList (w :: acc) from rfl,
        spine_sizes_encode (n - w) w (w :: acc) (if h : n - w = 0 then Or.inl h else Or.inr ⟨hp, by omega⟩)]
      conv => rhs; rw [greedy, ite_eq_right hn, ite_eq_right (by omega), ite_eq_left hle]
    · rw [ite_eq_right (by omega)]
      have hh := perfect_half hp (by omega)
      have hodd := perfect_odd hp
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      simp only [Lynx.Term.false, bind, Except.bind, hd]
      rw [spine_sizes_encode n (w / 2) acc (Or.inr ⟨hh, by omega⟩)]
      conv => rhs; rw [greedy, ite_eq_right hn, ite_eq_right (by omega), ite_eq_right hle]
      rfl
termination_by 2 * n + w
decreasing_by all_goals omega

theorem spine_sizes1_encode (n : Nat) :
    Erlang.skew_list.«spine_sizes/1» (.integer n) = .ok (encodeIntList (sizes n)) := by
  obtain ⟨hp, hlt⟩ := topSize_spec n 1 perfect_one
  have ht : Erlang.skew_list.«top_size/2» (.integer n) (.integer 1) = .ok (.integer (topSize n 1)) :=
    top_size_encode n 1
  simp only [Erlang.skew_list.«spine_sizes/1», bind, Except.bind, ht, sizes]
  exact spine_sizes_encode n (topSize n 1) [] (if h : n = 0 then Or.inl h else Or.inr ⟨hp, hlt⟩)

theorem fill_tree_gen (w : Int) (hw : w ≠ 1 ∧ w ≠ 3 ∧ w ≠ 7 ∧ w ≠ 15) (x r : Lynx.Term) :
    Erlang.skew_list.«fill_tree/2» (.integer w) (.cons x r) =
      (do
        let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let a ← Erlang.skew_list.«fill_tree/2» h r
        (match a with
          | Lynx.Term.tuple ⟨[l, r1]⟩ => do
            let b ← Erlang.skew_list.«fill_tree/2» h r1
            (match b with
              | Lynx.Term.tuple ⟨[rt, r2]⟩ => pure (Lynx.Term.tuple #[Lynx.Term.tuple #[x, l, rt], r2])
              | e => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "badmatch", e])))
          | e => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "badmatch", e])))) := by
  rw [Erlang.skew_list.«fill_tree/2».eq_def]
  split
  case h_5 =>
    rename_i _ _ _ _ heq _ _ _ _
    injection heq with e1 e2
    subst e1 e2
    rfl
  all_goals simp_all

theorem fill_tree_rev_gen (w : Int) (hw : w ≠ 1 ∧ w ≠ 3 ∧ w ≠ 7 ∧ w ≠ 15) (xs : Lynx.Term) :
    Erlang.skew_list.«fill_tree_rev/2» (.integer w) xs =
      (do
        let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let a ← Erlang.skew_list.«fill_tree_rev/2» h xs
        (match a with
          | Lynx.Term.tuple ⟨[rt, r1]⟩ => do
            let b ← Erlang.skew_list.«fill_tree_rev/2» h r1
            (match b with
              | Lynx.Term.tuple ⟨[l, Lynx.Term.cons x r2]⟩ =>
                pure (Lynx.Term.tuple #[Lynx.Term.tuple #[x, l, rt], r2])
              | e => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "badmatch", e])))
          | e => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "badmatch", e])))) := by
  rw [Erlang.skew_list.«fill_tree_rev/2».eq_def]
  split <;> first | rfl | simp_all

/-- Position `k` of the tree is element `k` of the list. -/
theorem fill_tree_encode (w : Nat) (ys : List Lynx.Term) (hp : Perfect w) (hl : w ≤ ys.length) :
    Erlang.skew_list.«fill_tree/2» (.integer w) (encodeList ys) =
      .ok (.tuple #[encodeTree (Tree.fillTree (fun k => ys.getD k .nil) w 0), encodeList (ys.drop w)]) := by
  have h1 := perfect_pos hp
  by_cases w1 : w = 1
  · subst w1
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), Tree.fillTree_one,
      Erlang.skew_list.«fill_tree/2».eq_def]
    rfl
  by_cases w3 : w = 3
  · subst w3
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), Tree.fillTree_three, Erlang.skew_list.«fill_tree/2».eq_def]
    rfl
  by_cases w7 : w = 7
  · subst w7
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), encodeList_drop ys 3 4 rfl (by omega), encodeList_drop ys 4 5 rfl (by omega), encodeList_drop ys 5 6 rfl (by omega), encodeList_drop ys 6 7 rfl (by omega), Tree.fillTree_seven, Erlang.skew_list.«fill_tree/2».eq_def]
    rfl
  by_cases w15 : w = 15
  · subst w15
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), encodeList_drop ys 3 4 rfl (by omega), encodeList_drop ys 4 5 rfl (by omega), encodeList_drop ys 5 6 rfl (by omega), encodeList_drop ys 6 7 rfl (by omega), encodeList_drop ys 7 8 rfl (by omega), encodeList_drop ys 8 9 rfl (by omega), encodeList_drop ys 9 10 rfl (by omega), encodeList_drop ys 10 11 rfl (by omega), encodeList_drop ys 11 12 rfl (by omega), encodeList_drop ys 12 13 rfl (by omega), encodeList_drop ys 13 14 rfl (by omega), encodeList_drop ys 14 15 rfl (by omega), Tree.fillTree_fifteen, Erlang.skew_list.«fill_tree/2».eq_def]
    rfl
  have hh := perfect_half hp (by omega)
  have hodd := perfect_odd hp
  have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
  rw [natCast_div2] at hd
  have hl1 := fill_tree_encode (w / 2) (ys.drop 1) hh (by simp; omega)
  have hl2 := fill_tree_encode (w / 2) ((ys.drop 1).drop (w / 2)) hh (by simp; omega)
  rw [encodeList_head ys (by omega), fill_tree_gen w (by omega)]
  simp only [bind, Except.bind, hd, hl1, hl2]
  rw [Tree.fillTree_big _ w 0 (by omega)]
  have e1 : Tree.fillTree (fun k => (ys.drop 1).getD k .nil) (w / 2) 0 =
      Tree.fillTree (fun k => ys.getD k .nil) (w / 2) (0 + 1) :=
    Tree.fillTree_shift _ _ _ _ _ hh (fun k _ => by rw [getD_drop]; congr 1; omega)
  have e2 : Tree.fillTree (fun k => ((ys.drop 1).drop (w / 2)).getD k .nil) (w / 2) 0 =
      Tree.fillTree (fun k => ys.getD k .nil) (w / 2) (0 + 1 + w / 2) :=
    Tree.fillTree_shift _ _ _ _ _ hh (fun k _ => by rw [getD_drop, getD_drop]; congr 1; omega)
  rw [← e1, ← e2, List.drop_drop, List.drop_drop, show 1 + w / 2 + w / 2 = w by omega]
  rfl
termination_by w
decreasing_by all_goals omega

/-- Position `k` of the tree is element `w - 1 - k` of the list. -/
theorem fill_tree_rev_encode (w : Nat) (ys : List Lynx.Term) (hp : Perfect w) (hl : w ≤ ys.length) :
    Erlang.skew_list.«fill_tree_rev/2» (.integer w) (encodeList ys) =
      .ok (.tuple #[encodeTree (Tree.fillTree (fun k => ys.getD (w - 1 - k) .nil) w 0), encodeList (ys.drop w)]) := by
  have h1 := perfect_pos hp
  by_cases w1 : w = 1
  · subst w1
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), Tree.fillTree_one,
      Erlang.skew_list.«fill_tree_rev/2».eq_def]
    rfl
  by_cases w3 : w = 3
  · subst w3
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), Tree.fillTree_three, Erlang.skew_list.«fill_tree_rev/2».eq_def]
    rfl
  by_cases w7 : w = 7
  · subst w7
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), encodeList_drop ys 3 4 rfl (by omega), encodeList_drop ys 4 5 rfl (by omega), encodeList_drop ys 5 6 rfl (by omega), encodeList_drop ys 6 7 rfl (by omega), Tree.fillTree_seven, Erlang.skew_list.«fill_tree_rev/2».eq_def]
    rfl
  by_cases w15 : w = 15
  · subst w15
    rw [show ys = ys.drop 0 from rfl, encodeList_drop ys 0 1 rfl (by omega), encodeList_drop ys 1 2 rfl (by omega), encodeList_drop ys 2 3 rfl (by omega), encodeList_drop ys 3 4 rfl (by omega), encodeList_drop ys 4 5 rfl (by omega), encodeList_drop ys 5 6 rfl (by omega), encodeList_drop ys 6 7 rfl (by omega), encodeList_drop ys 7 8 rfl (by omega), encodeList_drop ys 8 9 rfl (by omega), encodeList_drop ys 9 10 rfl (by omega), encodeList_drop ys 10 11 rfl (by omega), encodeList_drop ys 11 12 rfl (by omega), encodeList_drop ys 12 13 rfl (by omega), encodeList_drop ys 13 14 rfl (by omega), encodeList_drop ys 14 15 rfl (by omega), Tree.fillTree_fifteen,
      Erlang.skew_list.«fill_tree_rev/2».eq_def]
    rfl
  have hh := perfect_half hp (by omega)
  have hodd := perfect_odd hp
  have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
  rw [natCast_div2] at hd
  have hr := fill_tree_rev_encode (w / 2) ys hh (by omega)
  have hl' := fill_tree_rev_encode (w / 2) (ys.drop (w / 2)) hh (by simp; omega)
  rw [List.drop_drop, encodeList_drop ys (w / 2 + w / 2) (w / 2 + w / 2 + 1) rfl (by omega)] at hl'
  rw [fill_tree_rev_gen w (by omega)]
  simp only [bind, Except.bind, hd, hr, hl']
  rw [Tree.fillTree_big _ w 0 (by omega)]
  have e0 : ys.getD (w - 1 - 0) .nil = ys.getD (w / 2 + w / 2) .nil := by congr 1; omega
  have e1 : Tree.fillTree (fun k => (ys.drop (w / 2)).getD (w / 2 - 1 - k) .nil) (w / 2) 0 =
      Tree.fillTree (fun k => ys.getD (w - 1 - k) .nil) (w / 2) (0 + 1) :=
    Tree.fillTree_shift _ _ _ _ _ hh (fun k _ => by rw [getD_drop]; congr 1; omega)
  have e2 : Tree.fillTree (fun k => ys.getD (w / 2 - 1 - k) .nil) (w / 2) 0 =
      Tree.fillTree (fun k => ys.getD (w - 1 - k) .nil) (w / 2) (0 + 1 + w / 2) :=
    Tree.fillTree_shift _ _ _ _ _ hh (fun k _ => by congr 1; omega)
  rw [← e1, ← e2, e0, show w / 2 + w / 2 + 1 = w by omega]
  rfl
termination_by w
decreasing_by all_goals omega

theorem fill_spine_encode : ∀ (ws : List Nat) (ys : List Lynx.Term), (∀ w ∈ ws, Perfect w) →
    ws.sum ≤ ys.length →
      Erlang.skew_list.«fill_spine/2» (encodeIntList ws) (encodeList ys) =
        .ok (encodeSpine (fillSpine (fun k => ys.getD k .nil) ws 0))
  | [], _, _, _ => rfl
  | w :: ws, ys, hp, hl => by
    simp only [List.sum_cons] at hl
    rw [Erlang.skew_list.«fill_spine/2».eq_def]
    have ht := fill_tree_encode w ys (hp w (by simp)) (by omega)
    have ih := fill_spine_encode ws (ys.drop w) (fun v hv => hp v (by simp [hv])) (by simp; omega)
    simp only [encodeIntList_cons, bind, Except.bind, ht, ih]
    have e : fillSpine (fun k => (ys.drop w).getD k .nil) ws 0 = fillSpine (fun k => ys.getD k .nil) ws (0 + w) :=
      fillSpine_shift _ _ ws 0 (0 + w) (fun v hv => hp v (by simp [hv])) (fun k _ => by rw [getD_drop]; congr 1; omega)
    rw [e]
    rfl

theorem fill_spine_rev_encode : ∀ (ws : List Nat) (ys : List Lynx.Term), (∀ w ∈ ws, Perfect w) →
    ws.sum ≤ ys.length →
      Erlang.skew_list.«fill_spine_rev/2» (encodeIntList ws) (encodeList ys) =
        .ok (.tuple #[encodeSpine (fillSpine (fun k => ys.getD (ws.sum - 1 - k) .nil) ws 0),
          encodeList (ys.drop ws.sum)])
  | [], _, _, _ => rfl
  | w :: ws, ys, hp, hl => by
    simp only [List.sum_cons] at hl
    rw [Erlang.skew_list.«fill_spine_rev/2».eq_def]
    have h1 := perfect_pos (hp w (by simp))
    have ih := fill_spine_rev_encode ws ys (fun v hv => hp v (by simp [hv])) (by omega)
    have ht := fill_tree_rev_encode w (ys.drop ws.sum) (hp w (by simp)) (by simp; omega)
    rw [List.drop_drop] at ht
    simp only [encodeIntList_cons, bind, Except.bind, ih, ht, List.sum_cons]
    have et : Tree.fillTree (fun k => (ys.drop ws.sum).getD (w - 1 - k) .nil) w 0 =
        Tree.fillTree (fun k => ys.getD (w + ws.sum - 1 - k) .nil) w 0 :=
      Tree.fillTree_shift _ _ _ _ _ (hp w (by simp)) (fun k _ => by rw [getD_drop]; congr 1; omega)
    have es : fillSpine (fun k => ys.getD (ws.sum - 1 - k) .nil) ws 0 =
        fillSpine (fun k => ys.getD (w + ws.sum - 1 - k) .nil) ws (0 + w) :=
      fillSpine_shift _ _ ws 0 (0 + w) (fun v hv => hp v (by simp [hv])) (fun k _ => by congr 1; omega)
    rw [et, es, show ws.sum + w = w + ws.sum by omega]
    rfl

theorem build_encode (xs : List Lynx.Term) :
    Erlang.skew_list.«build/2» (.integer xs.length) (encodeList xs) = .ok (encode (SkewList.fromList xs)) := by
  obtain ⟨hp, _, hsum⟩ := sizes_spec xs.length
  have hf := fill_spine_encode (sizes xs.length) xs hp (by omega)
  simp only [Erlang.skew_list.«build/2», bind, Except.bind, spine_sizes1_encode, hf]
  have hb := SkewList.build_eq (fun k => xs.getD (k - 1) .nil) xs.length
  rw [range_getD] at hb
  rw [← hb]
  have e : fillSpine (fun k => xs.getD k .nil) (sizes xs.length) 0 =
      fillSpine (fun k => xs.getD (k - 1) .nil) (sizes xs.length) 1 :=
    fillSpine_shift _ _ _ 0 1 hp (fun k _ => by congr 1; omega)
  rw [e]
  rfl

theorem build_rev_encode (xs : List Lynx.Term) :
    Erlang.skew_list.«build_rev/2» (.integer xs.length) (encodeList xs) =
      .ok (encode (SkewList.fromList xs.reverse)) := by
  obtain ⟨hp, _, hsum⟩ := sizes_spec xs.length
  have hf := fill_spine_rev_encode (sizes xs.length) xs hp (by omega)
  simp only [Erlang.skew_list.«build_rev/2», bind, Except.bind, spine_sizes1_encode, hf]
  have hb := SkewList.build_eq (fun k => xs.getD (xs.length - k) .nil) xs.length
  rw [range_getD_rev] at hb
  rw [← hb]
  have e : fillSpine (fun k => xs.getD ((sizes xs.length).sum - 1 - k) .nil) (sizes xs.length) 0 =
      fillSpine (fun k => xs.getD (xs.length - k) .nil) (sizes xs.length) 1 :=
    fillSpine_shift _ _ _ 0 1 hp (fun k _ => by rw [hsum]; congr 1; omega)
  rw [e]
  rfl

end SkewProofs
