namespace SkewProofs

open SkewModel

/-! Tier 2 refinement and oracle links, each for every dispatcher `d`. -/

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

theorem foldl_refines (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldl/3» d f acc (encode m) =
      if isFun f 2 then m.foldlM (call2 d f) acc
      else .error (.error (.atom "function_clause")) := by
  have h2 : Erlang.erlang.«is_function/2» f (.integer 2) =
      .ok (if isFun f 2 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 2
  simp only [Erlang.skew_list.«foldl/3», encode, h2, Lynx.Except.guard, Lynx.Except.tryWith]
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
  have h2 : Erlang.erlang.«is_function/2» f (.integer 2) =
      .ok (if isFun f 2 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 2
  simp only [Erlang.lists.«foldl/3», h2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp only [hf, if_true, Lynx.Term.true]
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
  have h2 : Erlang.erlang.«is_function/2» f (.integer 2) =
      .ok (if isFun f 2 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 2
  simp only [Erlang.skew_list.«foldr/3», encode, h2, Lynx.Except.guard, Lynx.Except.tryWith]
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
  have h2 : Erlang.erlang.«is_function/2» f (.integer 2) =
      .ok (if isFun f 2 then Lynx.Term.true else Lynx.Term.false) := is_function_link f 2
  simp only [Erlang.lists.«foldr/3», h2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, foldr_1_link d f xs acc]
  · simp [hf, Lynx.Term.false]

/-- The skew fold and the `lists` fold compute the same `Except` value. -/
theorem foldr_agrees (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«foldr/3» d f acc (encode m) = Erlang.lists.«foldr/3» d f acc (encodeList m.toList) := by
  rw [foldr_refines d f acc m hv, foldr_link, SkewList.foldrM_order]

end SkewProofs
