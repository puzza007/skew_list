namespace SkewProofs

open SkewModel

/-! Tier 2 refinement and oracle links, each for every dispatcher `d`. -/

set_option hygiene false in
/-- Opens a higher-order law proof: takes the `requires` bound, fixes the
dispatcher as `D`, splits `is_valid(S) andalso <oracle helper>` into `hv` and
`hret`, and replaces `S` by `encode m` with `hm : m.Valid`. Hygiene is off so
the proof can use those names. -/
macro "apply_law_intro" req:ident : tactic => `(tactic| (
  obtain ⟨b, hb⟩ := requires
  refine ⟨b, fun depth hd => ?_⟩
  have r := hb depth hd
  simp only [Lynx.apply_eq] at r ⊢
  generalize Lynx.Dispatcher.ofTable Erlang.program.fun_table depth = D at r ⊢
  simp only [$req:ident, Lynx.Term.true] at r
  rw [Lynx.Except.andAlso_eq_true] at r
  obtain ⟨hv, hret⟩ := r
  obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv))

/-- How the translated code calls `F` with an element and an accumulator. -/
abbrev call2 (d : Lynx.Dispatcher) (f : Lynx.Term) (x a : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Lynx.Dispatcher.pure d f #[x, a]

theorem foldl_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (t : Tree Lynx.Term) (w : Nat) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list.«foldl_tree/4» d f acc (.integer w) (encodeTree t) = t.foldlM (call2 d f) acc
  | .leaf x, w, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«foldl_tree/4».eq_def]
    simp [encodeTree, Tree.foldlM, call2]
  | .node x l r, w, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«foldl_tree/4».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), natCast_div2]
      have hc : call2 d f x acc = Lynx.Dispatcher.pure d f #[x, acc] := rfl
      simp only [bind, Except.bind, Tree.foldlM, hc]
      cases Lynx.Dispatcher.pure d f #[x, acc] with
      | error e => rfl
      | ok a1 =>
        simp only []
        rw [foldl_tree_encode d f l (w / 2) a1 hl]
        cases l.foldlM (call2 d f) a1 with
        | error e => rfl
        | ok a2 => exact foldl_tree_encode d f r (w / 2) a2 hr
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem foldl_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«foldl_spine/3» d f acc (encodeSpine ts) =
        ts.foldlM (fun a p => p.2.foldlM (call2 d f) a) acc
  | [], acc, _ => rfl
  | (w, t) :: rest, acc, hs => by
    rw [Erlang.skew_list.«foldl_spine/3».eq_def]
    simp only [encodeSpine, List.foldlM_cons, bind, Except.bind,
      foldl_tree_encode d f t w acc (hs (w, t) (by simp))]
    cases t.foldlM (call2 d f) acc with
    | error e => rfl
    | ok a => exact foldl_spine_encode d f rest a (fun p hp => hs p (by simp [hp]))

/-- Whether `f` is a fun of arity `n`, as `erlang:is_function/2` decides it. -/
def isFun (f : Lynx.Term) (n : Nat) : Bool :=
  match f with
  | .function _ _ _ a _ => a == n
  | _ => false

theorem is_function_link (f : Lynx.Term) (n : Nat) :
    Erlang.erlang.«is_function/2» f (.integer n) = .ok (if isFun f n then Lynx.Term.true else Lynx.Term.false) := by
  cases f <;> simp [Erlang.erlang.«is_function/2», isFun, show ¬ ((n : Int) < 0) by omega, Int.natCast_inj]

/-- `erlang:is_function/2` at the two arities the translated code tests. -/
theorem is_function_1 (f : Lynx.Term) : Erlang.erlang.«is_function/2» f (.integer 1) =
    .ok (if isFun f 1 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 1

theorem is_function_2 (f : Lynx.Term) : Erlang.erlang.«is_function/2» f (.integer 2) =
    .ok (if isFun f 2 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 2

theorem foldl_refines (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldl/3» d f acc (encode m) =
      if isFun f 2 then m.foldlM (call2 d f) acc
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.skew_list.«foldl/3», encode, is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, foldl_spine_encode d f m.trees acc hv.1, SkewList.foldlM]
  · simp [hf, Lynx.Term.false]

theorem foldl_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
      Erlang.lists.«foldl_1/3» d f acc (encodeList xs) = xs.foldlM (fun a x => call2 d f x a) acc
  | [], acc => rfl
  | x :: xs, acc => by
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only [encodeList, encodeListOnto, List.foldlM_cons, bind, Except.bind, call2]
    cases Lynx.Dispatcher.pure d f #[x, acc] with
    | error e => rfl
    | ok a =>
      have := foldl_1_link d f xs a
      simp only [encodeList] at this
      exact this

theorem foldl_link (d : Lynx.Dispatcher) (f acc : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«foldl/3» d f acc (encodeList xs) =
      if isFun f 2 then xs.foldlM (fun a x => call2 d f x a) acc
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.lists.«foldl/3», is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp only [hf, ite_true, Lynx.Term.true]
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [encodeList, encodeListOnto, List.foldlM_cons, bind, Except.bind, call2]
      cases Lynx.Dispatcher.pure d f #[x, acc] with
      | error e => rfl
      | ok a =>
        have := foldl_1_link d f xs a
        simp only [encodeList] at this
        exact this
  · simp [hf, Lynx.Term.false]

/-- The skew fold and the `lists` fold compute the same `Except` value. -/
theorem foldl_agrees (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldl/3» d f acc (encode m) = Erlang.lists.«foldl/3» d f acc (encodeList m.toList) := by
  rw [foldl_refines d f acc m hv, foldl_link, SkewList.foldlM_order]

/-! ### foldr -/

theorem foldr_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (t : Tree Lynx.Term) (w : Nat) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list.«foldr_tree/4» d f acc (.integer w) (encodeTree t) = t.foldrM (call2 d f) acc
  | .leaf x, w, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«foldr_tree/4».eq_def]
    simp [encodeTree, Tree.foldrM, call2]
  | .node x l r, w, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«foldr_tree/4».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), natCast_div2]
      simp only [bind, Except.bind, Tree.foldrM]
      rw [foldr_tree_encode d f r (w / 2) acc hr]
      cases r.foldrM (call2 d f) acc with
      | error e => rfl
      | ok a1 =>
        simp only []
        rw [foldr_tree_encode d f l (w / 2) a1 hl]
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem foldr_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«foldr_spine/3» d f acc (encodeSpine ts) =
        ts.foldrM (fun p a => p.2.foldrM (call2 d f) a) acc
  | [], acc, _ => rfl
  | (w, t) :: rest, acc, hs => by
    rw [Erlang.skew_list.«foldr_spine/3».eq_def]
    simp only [encodeSpine, List.foldrM_cons, bind, Except.bind,
      foldr_spine_encode d f rest acc (fun p hp => hs p (by simp [hp]))]
    cases rest.foldrM (fun p a => p.2.foldrM (call2 d f) a) acc with
    | error e => rfl
    | ok a => exact foldr_tree_encode d f t w a (hs (w, t) (by simp))

theorem foldr_refines (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldr/3» d f acc (encode m) =
      if isFun f 2 then m.foldrM (call2 d f) acc
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.skew_list.«foldr/3», encode, is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, foldr_spine_encode d f m.trees acc hv.1, SkewList.foldrM]
  · simp [hf, Lynx.Term.false]

theorem foldr_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
      Erlang.lists.«foldr_1/3» d f acc (encodeList xs) = xs.foldrM (call2 d f) acc
  | [], acc => rfl
  | x :: xs, acc => by
    rw [Erlang.lists.«foldr_1/3».eq_def]
    have := foldr_1_link d f xs acc
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, List.foldrM_cons, bind, Except.bind, this]

theorem foldr_link (d : Lynx.Dispatcher) (f acc : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«foldr/3» d f acc (encodeList xs) =
      if isFun f 2 then xs.foldrM (call2 d f) acc
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.lists.«foldr/3», is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, foldr_1_link d f xs acc]
  · simp [hf, Lynx.Term.false]

/-- The skew fold and the `lists` fold compute the same `Except` value. -/
theorem foldr_agrees (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldr/3» d f acc (encode m) = Erlang.lists.«foldr/3» d f acc (encodeList m.toList) := by
  rw [foldr_refines d f acc m hv, foldr_link, SkewList.foldrM_order]

/-! ### map -/

/-- How the translated code calls `F` with one element. -/
abbrev call1 (d : Lynx.Dispatcher) (f : Lynx.Term) (x : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Lynx.Dispatcher.pure d f #[x]

theorem map_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
      Erlang.skew_list.«map_tree/3» d f (.integer w) (encodeTree t) = encodeTree <$> t.mapM (call1 d f)
  | .leaf x, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«map_tree/3».eq_def]
    simp [encodeTree, Tree.mapM, call1]
    cases Lynx.Dispatcher.pure d f #[x] <;> rfl
  | .node x l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«map_tree/3».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), natCast_div2]
      simp only [bind, Except.bind, Tree.mapM, call1]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok y =>
        simp only []
        rw [map_tree_encode d f l (w / 2) hl]
        cases hlm : l.mapM (call1 d f) with
        | error e => rfl
        | ok l' =>
          simp only [Functor.map, Except.map]
          rw [map_tree_encode d f r (w / 2) hr]
          cases hrm : r.mapM (call1 d f) with
          | error e => rfl
          | ok r' => rfl
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem map_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«map_spine/2» d f (encodeSpine ts) =
        encodeSpine <$> ts.mapM (SkewList.mapEntry (call1 d f))
  | [], _ => rfl
  | (w, t) :: rest, hs => by
    rw [Erlang.skew_list.«map_spine/2».eq_def]
    simp only [encodeSpine, List.mapM_cons, SkewList.mapEntry, bind, Except.bind,
      map_tree_encode d f t w (hs (w, t) (by simp))]
    cases t.mapM (call1 d f) with
    | error e => rfl
    | ok t' =>
      simp only [Functor.map, Except.map, pure, Except.pure]
      rw [map_spine_encode d f rest (fun p hp => hs p (by simp [hp]))]
      cases rest.mapM (SkewList.mapEntry (call1 d f)) with
      | error e => rfl
      | ok rest' => rfl

theorem map_refines (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«map/2» d f (encode m) =
      if isFun f 1 then encode <$> m.mapM (call1 d f)
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.skew_list.«map/2», encode, is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp only [hf, ite_true, Lynx.Term.true, map_spine_encode d f m.trees hv.1, SkewList.mapM, bind,
      Except.bind]
    cases m.trees.mapM (SkewList.mapEntry (call1 d f)) <;> rfl
  · simp [hf, Lynx.Term.false]

theorem map_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (xs : List Lynx.Term),
      Erlang.lists.«map_1/2» d f (encodeList xs) = encodeList <$> xs.mapM (call1 d f)
  | [] => rfl
  | x :: xs => by
    rw [Erlang.lists.«map_1/2».eq_def]
    have := map_1_link d f xs
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, List.mapM_cons, bind, Except.bind, this, call1]
    cases Lynx.Dispatcher.pure d f #[x] with
    | error e => rfl
    | ok y =>
      cases xs.mapM (call1 d f) <;> rfl

theorem map_link (d : Lynx.Dispatcher) (f : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«map/2» d f (encodeList xs) =
      if isFun f 1 then encodeList <$> xs.mapM (call1 d f)
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.lists.«map/2», is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp only [hf, ite_true, Lynx.Term.true]
    cases xs with
    | nil => rfl
    | cons x xs =>
      have := map_1_link d f xs
      simp only [encodeList] at this
      simp only [encodeList, encodeListOnto, List.mapM_cons, bind, Except.bind, this, call1]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok y => cases xs.mapM (call1 d f) <;> rfl
  · simp [hf, Lynx.Term.false]

/-- The skew map and `lists:map/2` agree: both raise `function_clause`, both
return lists with the same elements (the skew one valid), or both raise the
same exception. -/
theorem map_agrees (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    (∃ m', m'.Valid ∧ Erlang.skew_list.«map/2» d f (encode m) = .ok (encode m') ∧
        Erlang.lists.«map/2» d f (encodeList m.toList) = .ok (encodeList m'.toList)) ∨
      (∃ e, Erlang.skew_list.«map/2» d f (encode m) = .error e ∧
        Erlang.lists.«map/2» d f (encodeList m.toList) = .error e) := by
  rw [map_refines d f m hv, map_link]
  by_cases hf : isFun f 1
  · simp only [hf, ite_true]
    have ho := SkewList.mapM_order (call1 d f) m
    rw [← ho]
    cases hm : m.mapM (call1 d f) with
    | ok m' => exact Or.inl ⟨m', SkewList.mapM_valid _ hv hm, rfl, rfl⟩
    | error e => exact Or.inr ⟨e, rfl, rfl⟩
  · simp only [hf]
    exact Or.inr ⟨_, rfl, rfl⟩

/-! ### filter

`skew_list:filter/2` is a left fold that collects kept elements, last kept
first, so it is modelled with `Tree.foldlM` and reuses `foldlM_order`. -/

/-- What `filter_keep/3` and `lists:filter/2` do with a predicate result. -/
def keepDecide (v : Lynx.Term) : Except Lynx.Exception Bool :=
  match v with
  | .atom "true" => .ok true
  | .atom "false" => .ok false
  | v => .error (.error (.tuple #[.atom "bad_filter", v]))

theorem keepDecide_other (v : Lynx.Term) (h1 : v = .atom "true" → False) (h2 : v = .atom "false" → False) :
    keepDecide v = .error (.error (.tuple #[.atom "bad_filter", v])) := by
  unfold keepDecide
  split
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · rfl

theorem filter_keep_eq (v x kept : Lynx.Term) :
    Erlang.skew_list.«filter_keep/3» v x kept =
      (do let b ← keepDecide v; pure (if b then Lynx.Term.cons x kept else kept)) := by
  simp only [Erlang.skew_list.«filter_keep/3»]
  split
  · rfl
  · rfl
  · next _ h1 h2 => rw [keepDecide_other _ h1 h2]; rfl

/-- One step of the kept-elements fold: call `P`, then keep or drop. -/
def filterStep (d : Lynx.Dispatcher) (p : Lynx.Term) (x : Lynx.Term) (ks : List Lynx.Term) :
    Except Lynx.Exception (List Lynx.Term) := do
  let v ← call1 d p x
  let b ← keepDecide v
  pure (if b then x :: ks else ks)

theorem filter_tree_encode (d : Lynx.Dispatcher) (p : Lynx.Term) :
    ∀ (t : Tree Lynx.Term) (w : Nat) (ks : List Lynx.Term), t.Shaped w →
      Erlang.skew_list.«filter_tree/4» d p (.integer w) (encodeTree t) (encodeList ks) =
        encodeList <$> t.foldlM (filterStep d p) ks
  | .leaf x, w, ks, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«filter_tree/4».eq_def]
    simp [encodeTree, Tree.foldlM, filterStep, call1, filter_keep_eq]
    cases Lynx.Dispatcher.pure d p #[x] with
    | error e => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases keepDecide v with
      | error e => rfl
      | ok b => cases b <;> rfl
  | .node x l r, w, ks, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«filter_tree/4».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), natCast_div2]
      simp only [bind, Except.bind, Tree.foldlM, filterStep, call1, filter_keep_eq]
      cases Lynx.Dispatcher.pure d p #[x] with
      | error e => rfl
      | ok v =>
        simp only []
        cases keepDecide v with
        | error e => rfl
        | ok b =>
          have hk : (if b then Lynx.Term.cons x (encodeList ks) else encodeList ks) =
              encodeList (if b then x :: ks else ks) := by cases b <;> rfl
          simp only [pure, Except.pure, hk]
          rw [filter_tree_encode d p l (w / 2) _ hl]
          cases l.foldlM (filterStep d p) (if b then x :: ks else ks) with
          | error e => rfl
          | ok ks2 => exact filter_tree_encode d p r (w / 2) ks2 hr
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem filter_spine_encode (d : Lynx.Dispatcher) (p : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (ks : List Lynx.Term), (∀ q ∈ ts, q.2.Shaped q.1) →
      Erlang.skew_list.«filter_spine/3» d p (encodeSpine ts) (encodeList ks) =
        encodeList <$> ts.foldlM (fun a q => q.2.foldlM (filterStep d p) a) ks
  | [], ks, _ => rfl
  | (w, t) :: rest, ks, hs => by
    rw [Erlang.skew_list.«filter_spine/3».eq_def]
    simp only [encodeSpine, List.foldlM_cons, bind, Except.bind,
      filter_tree_encode d p t w ks (hs (w, t) (by simp))]
    cases t.foldlM (filterStep d p) ks with
    | error e => rfl
    | ok ks1 => exact filter_spine_encode d p rest ks1 (fun q hq => hs q (by simp [hq]))

theorem filter_refines (d : Lynx.Dispatcher) (p : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«filter/2» d p (encode m) =
      if isFun p 1 then (fun ks => encode (SkewList.consAll ks SkewList.new)) <$> m.foldlM (filterStep d p) []
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.skew_list.«filter/2», encode, is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun p 1
  · have hs := filter_spine_encode d p m.trees [] hv.1
    simp only [encodeList, encodeListOnto] at hs
    simp only [hf, ite_true, Lynx.Term.true, hs, SkewList.foldlM, bind, Except.bind, new_refines]
    cases m.trees.foldlM (fun a q => q.2.foldlM (filterStep d p) a) [] with
    | error e => rfl
    | ok ks =>
      have hb := build_rev_encode ks
      have hc : SkewList.consAll ks SkewList.new = SkewList.fromList ks.reverse := by
        have := SkewList.consAll_eq_foldr ks.reverse SkewList.new
        rw [List.reverse_reverse] at this
        rw [this]; rfl
      simp only [Functor.map, Except.map, length_encodeList, hb, hc]
      rfl
  · simp [hf, Lynx.Term.false]

/-- `lists:filter/2`'s comprehension, on Lean lists. -/
def filterL (d : Lynx.Dispatcher) (p : Lynx.Term) : List Lynx.Term → Except Lynx.Exception (List Lynx.Term)
  | [] => .ok []
  | x :: xs => do
    let v ← call1 d p x
    let b ← keepDecide v
    if b then do
      let r ← filterL d p xs
      pure (x :: r)
    else filterL d p xs

theorem filter_lc_link (d : Lynx.Dispatcher) (p : Lynx.Term) :
    ∀ (xs : List Lynx.Term),
      Erlang.lists.«-filter/2-lc$^0/1-/2» d (encodeList xs) p = encodeList <$> filterL d p xs
  | [] => rfl
  | x :: xs => by
    have ih := filter_lc_link d p xs
    simp only [encodeList] at ih
    rw [Erlang.lists.«-filter/2-lc$^0/1-/2».eq_def]
    simp only [encodeList, encodeListOnto, filterL, call1, bind, Except.bind]
    cases Lynx.Dispatcher.pure d p #[x] with
    | error e => rfl
    | ok v =>
      simp only []
      split
      · simp only [keepDecide, ih]
        cases filterL d p xs <;> rfl
      · simp [keepDecide, ih]
      · next _ h1 h2 => rw [keepDecide_other _ h1 h2]; rfl

theorem filter_link (d : Lynx.Dispatcher) (p : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«filter/2» d p (encodeList xs) =
      if isFun p 1 then encodeList <$> filterL d p xs
      else .error (.error (.atom "function_clause")) := by
  simp only [Erlang.lists.«filter/2», is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun p 1
  · simp [hf, Lynx.Term.true, filter_lc_link d p xs]
  · simp [hf, Lynx.Term.false]

theorem foldl_filterL (d : Lynx.Dispatcher) (p : Lynx.Term) :
    ∀ (xs ks : List Lynx.Term),
      xs.foldlM (fun a x => filterStep d p x a) ks = (fun r => r.reverse ++ ks) <$> filterL d p xs
  | [], ks => rfl
  | x :: xs, ks => by
    simp only [List.foldlM_cons, filterStep, filterL, bind, Except.bind]
    cases call1 d p x with
    | error e => rfl
    | ok v =>
      simp only []
      cases keepDecide v with
      | error e => rfl
      | ok b =>
        have ih1 := foldl_filterL d p xs ks
        have ih2 := foldl_filterL d p xs (x :: ks)
        simp only [filterStep, bind, Except.bind, pure, Except.pure] at ih1 ih2
        cases b
        · simp only [pure, Except.pure, Bool.false_eq_true, ite_false]
          exact ih1
        · simp only [pure, Except.pure, ite_true]
          rw [ih2]
          cases filterL d p xs <;> simp [Functor.map, Except.map]

/-- The skew filter and `lists:filter/2` either both return the same kept
elements (the skew result is `fromList` of them, so valid) or both raise the
same exception. -/
theorem filter_agrees (d : Lynx.Dispatcher) (p : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    (∃ r, Erlang.skew_list.«filter/2» d p (encode m) = .ok (encode (SkewList.fromList r)) ∧
        Erlang.lists.«filter/2» d p (encodeList m.toList) = .ok (encodeList r)) ∨
      (∃ e, Erlang.skew_list.«filter/2» d p (encode m) = .error e ∧
        Erlang.lists.«filter/2» d p (encodeList m.toList) = .error e) := by
  rw [filter_refines d p m hv, filter_link]
  by_cases hf : isFun p 1
  · simp only [hf, ite_true, SkewList.foldlM_order, foldl_filterL]
    cases filterL d p m.toList with
    | ok r =>
      refine Or.inl ⟨r, ?_, rfl⟩
      simp only [Functor.map, Except.map, List.append_nil, SkewList.consAll_eq_foldr, SkewList.fromList]
    | error e => exact Or.inr ⟨e, rfl, rfl⟩
  · simp only [hf]
    exact Or.inr ⟨_, rfl, rfl⟩

end SkewProofs
