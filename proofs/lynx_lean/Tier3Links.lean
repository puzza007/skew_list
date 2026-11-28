namespace SkewProofs

open SkewModel

/-! Tier 3 refinements and oracle links. -/

/-- The `function_clause` error. -/
abbrev fcError : Lynx.Exception := .error (.atom "function_clause")

/-! ### last -/

theorem last_tree_encode : ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
    Erlang.skew_list.«last_tree/2» (.integer w) (encodeTree t) = .ok t.lastElem
  | .leaf x, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«last_tree/2».eq_def]
    simp [encodeTree, Tree.lastElem]
  | .node x l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, _, hr⟩ := h'
    rw [Erlang.skew_list.«last_tree/2».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), natCast_div2]
      simp only [bind, Except.bind, Tree.lastElem]
      exact last_tree_encode r (w / 2) hr
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem last_spine_encode : ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
    Erlang.skew_list.«last_spine/1» (encodeSpine ts) =
      match ts.getLast? with
      | some p => .ok p.2.lastElem
      | none => .error fcError
  | [], _ => rfl
  | [(w, t)], hs => by
    rw [Erlang.skew_list.«last_spine/1».eq_def]
    simp [encodeSpine, last_tree_encode t w (hs (w, t) (by simp))]
  | (w, t) :: (w2, t2) :: rest, hs => by
    have ih := last_spine_encode ((w2, t2) :: rest) (fun p hp => hs p (by simp [hp]))
    rw [Erlang.skew_list.«last_spine/1».eq_def]
    simp only [encodeSpine] at ih ⊢
    rw [ih]
    simp [List.getLast?_cons]

theorem last_refines (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«last/1» (encode m) =
      match m.toList.getLast? with
      | some y => .ok y
      | none => .error fcError := by
  simp only [Erlang.skew_list.«last/1», encode, last_spine_encode m.trees hv.1, SkewList.toList_getLast?]
  cases m.trees.getLast? <;> rfl

theorem last_2_link : ∀ (e : Lynx.Term) (es : List Lynx.Term),
    Erlang.lists.«last/2» e (encodeList es) = .ok (es.getLast?.getD e)
  | e, [] => rfl
  | e, x :: xs => by
    rw [Erlang.lists.«last/2».eq_def]
    have := last_2_link x xs
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, this, List.getLast?_cons]
    rfl

theorem last_link (xs : List Lynx.Term) :
    Erlang.lists.«last/1» (encodeList xs) =
      match xs.getLast? with
      | some y => .ok y
      | none => .error fcError := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have := last_2_link x xs
    simp only [encodeList] at this
    simp only [Erlang.lists.«last/1», encodeList, encodeListOnto, this, List.getLast?_cons]

theorem last_agrees (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«last/1» (encode m) = Erlang.lists.«last/1» (encodeList m.toList) := by
  rw [last_refines m hv, last_link]

/-! ### member -/

/-- `X =:= Y`, as both `erlang:'=:='/2` and Lynx's model of `lists:member/2`
decide it. -/
def eqx (x y : Lynx.Term) : Bool := Lynx.Term.equalExact (Lynx.Term.fuel x y) x y

/-- An Erlang boolean. -/
def boolTerm (b : Bool) : Lynx.Term := if b then Lynx.Term.true else Lynx.Term.false

theorem eqx_link (x y : Lynx.Term) : Erlang.erlang.«=:=/2» x y = .ok (boolTerm (eqx x y)) := by
  simp only [Erlang.erlang.«=:=/2», boolTerm, eqx]
  split <;> simp_all

theorem orElse_boolTerm (b : Bool) (r : Except Lynx.Exception Lynx.Term) :
    Lynx.Except.orElse (.ok (boolTerm b)) r = if b then .ok (.atom "true") else r := by
  cases b <;> rfl

theorem member_tree_encode (x : Lynx.Term) : ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
    Erlang.skew_list.«member_tree/3» x (.integer w) (encodeTree t) = .ok (boolTerm (t.toList.any (eqx x)))
  | .leaf y, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«member_tree/3».eq_def]
    simp [encodeTree, Tree.toList, eqx_link]
  | .node y l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    rw [Erlang.skew_list.«member_tree/3».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vy vl vr htup _
      cases htup
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      simp only [eqx_link, orElse_boolTerm, bind, Except.bind, hd, member_tree_encode x l (w / 2) hl,
        member_tree_encode x r (w / 2) hr, Tree.toList, List.any_cons, List.any_append]
      cases eqx x y <;> cases l.toList.any (eqx x) <;> cases r.toList.any (eqx x) <;> rfl
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem member_spine_encode (x : Lynx.Term) : ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
    Erlang.skew_list.«member_spine/2» x (encodeSpine ts) =
      .ok (boolTerm ((ts.flatMap (fun p => p.2.toList)).any (eqx x)))
  | [], _ => rfl
  | (w, t) :: rest, hs => by
    rw [Erlang.skew_list.«member_spine/2».eq_def]
    simp only [encodeSpine, member_tree_encode x t w (hs (w, t) (by simp)), orElse_boolTerm,
      member_spine_encode x rest (fun p hp => hs p (by simp [hp])), List.flatMap_cons, List.any_append]
    cases t.toList.any (eqx x) <;> rfl

theorem member_refines (x : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«member/2» x (encode m) = .ok (boolTerm (m.toList.any (eqx x))) := by
  simp only [Erlang.skew_list.«member/2», encode, member_spine_encode x m.trees hv.1, SkewList.toList]

theorem member_link (x : Lynx.Term) : ∀ (xs : List Lynx.Term),
    Erlang.lists.«member/2» x (encodeList xs) = .ok (boolTerm (xs.any (eqx x)))
  | [] => rfl
  | y :: ys => by
    have := member_link x ys
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, Erlang.lists.«member/2», List.any_cons]
    unfold eqx
    cases Lynx.Term.equalExact (Lynx.Term.fuel x y) x y
    · simp only [Bool.false_or, if_false, Bool.false_eq_true]; exact this
    · rfl

theorem member_agrees (x : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«member/2» x (encode m) = Erlang.lists.«member/2» x (encodeList m.toList) := by
  rw [member_refines x m hv, member_link]

/-! ### all and any -/

/-- What `skew_list:bool/1` and the `case` in `lists:all/2`/`any/2` do with a
predicate result. -/
def caseBool (v : Lynx.Term) : Except Lynx.Exception Bool :=
  match v with
  | .atom "true" => .ok true
  | .atom "false" => .ok false
  | v => .error (.error (.tuple #[.atom "case_clause", v]))

theorem caseBool_other (v : Lynx.Term) (h1 : v = .atom "true" → False) (h2 : v = .atom "false" → False) :
    caseBool v = .error (.error (.tuple #[.atom "case_clause", v])) := by
  unfold caseBool
  split
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · rfl

theorem bool_eq (v : Lynx.Term) : Erlang.skew_list.«bool/1» v = boolTerm <$> caseBool v := by
  simp only [Erlang.skew_list.«bool/1»]
  split
  · rfl
  · rfl
  · next _ h1 h2 => rw [caseBool_other _ h1 h2]; rfl

/-- Calling the predicate and reading its result. -/
def pd (d : Lynx.Dispatcher) (f x : Lynx.Term) : Except Lynx.Exception Bool := do
  let v ← call1 d f x
  caseBool v

theorem andAlso_map (e : Except Lynx.Exception Bool) (r : Except Lynx.Exception Lynx.Term) :
    Lynx.Except.andAlso (boolTerm <$> e) r = (do let b ← e; if b then r else .ok (.atom "false")) := by
  cases e with
  | error x => rfl
  | ok b => cases b <;> rfl

theorem orElse_map (e : Except Lynx.Exception Bool) (r : Except Lynx.Exception Lynx.Term) :
    Lynx.Except.orElse (boolTerm <$> e) r = (do let b ← e; if b then .ok (.atom "true") else r) := by
  cases e with
  | error x => rfl
  | ok b => cases b <;> rfl

theorem all_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) : ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
    Erlang.skew_list.«all_tree/3» d f (.integer w) (encodeTree t) = boolTerm <$> t.allM (pd d f)
  | .leaf x, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«all_tree/3».eq_def]
    simp [encodeTree, Tree.allM, pd, call1]
    cases Lynx.Dispatcher.pure d f #[x] with
    | error e => rfl
    | ok v => simp only [bind, Except.bind, bool_eq]
  | .node x l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    rw [Erlang.skew_list.«all_tree/3».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      simp only [bind, Except.bind, hd, Tree.allM, pd, call1]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok v =>
        simp only [bool_eq, andAlso_map, all_tree_encode d f l (w / 2) hl, all_tree_encode d f r (w / 2) hr,
          bind, Except.bind]
        cases caseBool v with
        | error e => rfl
        | ok b =>
          cases b
          all_goals simp only [pure, Except.pure, Bool.false_eq_true, if_false, if_true, Functor.map, Except.map,
            boolTerm, Lynx.Term.true, Lynx.Term.false]
          all_goals first
            | rfl
            | (cases l.allM (pd d f) with
                | error e => rfl
                | ok b2 => cases b2 <;> simp [Functor.map, Except.map, pure, Except.pure, Bool.false_eq_true, boolTerm, Lynx.Term.true, Lynx.Term.false])
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem all_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«all_spine/2» d f (encodeSpine ts) = boolTerm <$> ts.allM (fun q => q.2.allM (pd d f))
  | [], _ => by
    rw [Erlang.skew_list.«all_spine/2».eq_def]
    simp [encodeSpine, List.allM_nil, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure,
      Except.pure]
    try rfl
  | (w, t) :: rest, hs => by
    rw [Erlang.skew_list.«all_spine/2».eq_def]
    simp only [encodeSpine, all_tree_encode d f t w (hs (w, t) (by simp)), andAlso_map,
      all_spine_encode d f rest (fun p hp => hs p (by simp [hp])), List.allM_cons]
    cases t.allM (pd d f) with
    | error e => rfl
    | ok b =>
      cases b
      all_goals first
        | rfl
        | (cases rest.allM (fun q => q.2.allM (pd d f)) <;> rfl)

theorem all_refines (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«all/2» d f (encode m) =
      if isFun f 1 then boolTerm <$> m.allM (pd d f) else .error fcError := by
  simp only [Erlang.skew_list.«all/2», encode, is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp [hf, Lynx.Term.true, all_spine_encode d f m.trees hv.1, SkewList.allM]
  · simp [hf, Lynx.Term.false]

theorem all_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) : ∀ (xs : List Lynx.Term),
    Erlang.lists.«all_1/2» d f (encodeList xs) = boolTerm <$> xs.allM (pd d f)
  | [] => by
    rw [Erlang.lists.«all_1/2».eq_def]
    simp [encodeList, encodeListOnto, List.allM_nil, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map,
      Except.map, pure, Except.pure]
    try rfl
  | x :: xs => by
    have ih := all_1_link d f xs
    simp only [encodeList] at ih
    rw [Erlang.lists.«all_1/2».eq_def]
    simp only [encodeList, encodeListOnto, List.allM_cons, pd, call1, bind, Except.bind]
    cases Lynx.Dispatcher.pure d f #[x] with
    | error e => rfl
    | ok v =>
      simp only []
      split
      · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
      · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
      · next _ h1 h2 => rw [caseBool_other _ h1 h2]; rfl

theorem all_link (d : Lynx.Dispatcher) (f : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«all/2» d f (encodeList xs) =
      if isFun f 1 then boolTerm <$> xs.allM (pd d f) else .error fcError := by
  simp only [Erlang.lists.«all/2», is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp only [hf, if_true, Lynx.Term.true]
    cases xs with
    | nil =>
      simp [encodeList, encodeListOnto, List.allM_nil, boolTerm, Functor.map, Except.map, pure, Except.pure,
        Lynx.Term.true, Lynx.Term.false]
      try rfl
    | cons x xs =>
      have ih := all_1_link d f xs
      simp only [encodeList] at ih
      simp only [encodeList, encodeListOnto, List.allM_cons, pd, call1, bind, Except.bind]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok v =>
        simp only []
        split
        · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
        · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
        · next _ h1 h2 => rw [caseBool_other _ h1 h2]; rfl
  · simp [hf, Lynx.Term.false]

theorem all_agrees (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«all/2» d f (encode m) = Erlang.lists.«all/2» d f (encodeList m.toList) := by
  rw [all_refines d f m hv, all_link, SkewList.allM_order]

theorem any_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) : ∀ (t : Tree Lynx.Term) (w : Nat), t.Shaped w →
    Erlang.skew_list.«any_tree/3» d f (.integer w) (encodeTree t) = boolTerm <$> t.anyM (pd d f)
  | .leaf x, w, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«any_tree/3».eq_def]
    simp [encodeTree, Tree.anyM, pd, call1]
    cases Lynx.Dispatcher.pure d f #[x] with
    | error e => rfl
    | ok v => simp only [bind, Except.bind, bool_eq]
  | .node x l r, w, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    rw [Erlang.skew_list.«any_tree/3».eq_def]
    simp only [encodeTree]
    split
    · rename_i heq; injection heq with h1; omega
    · rename_i vx vl vr htup _
      cases htup
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      simp only [bind, Except.bind, hd, Tree.anyM, pd, call1]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok v =>
        simp only [bool_eq, orElse_map, any_tree_encode d f l (w / 2) hl, any_tree_encode d f r (w / 2) hr,
          bind, Except.bind]
        cases caseBool v with
        | error e => rfl
        | ok b =>
          cases b
          all_goals simp only [pure, Except.pure, Bool.false_eq_true, if_false, if_true, Functor.map, Except.map,
            boolTerm, Lynx.Term.true, Lynx.Term.false]
          all_goals first
            | rfl
            | (cases l.anyM (pd d f) with
                | error e => rfl
                | ok b2 => cases b2 <;> simp [Functor.map, Except.map, pure, Except.pure, Bool.false_eq_true, boolTerm, Lynx.Term.true, Lynx.Term.false])
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem any_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«any_spine/2» d f (encodeSpine ts) = boolTerm <$> ts.anyM (fun q => q.2.anyM (pd d f))
  | [], _ => by
    rw [Erlang.skew_list.«any_spine/2».eq_def]
    simp [encodeSpine, List.anyM_nil, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure,
      Except.pure]
    try rfl
  | (w, t) :: rest, hs => by
    rw [Erlang.skew_list.«any_spine/2».eq_def]
    simp only [encodeSpine, any_tree_encode d f t w (hs (w, t) (by simp)), orElse_map,
      any_spine_encode d f rest (fun p hp => hs p (by simp [hp])), List.anyM_cons]
    cases t.anyM (pd d f) with
    | error e => rfl
    | ok b =>
      cases b
      all_goals first
        | rfl
        | (cases rest.anyM (fun q => q.2.anyM (pd d f)) <;> rfl)

theorem any_refines (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«any/2» d f (encode m) =
      if isFun f 1 then boolTerm <$> m.anyM (pd d f) else .error fcError := by
  simp only [Erlang.skew_list.«any/2», encode, is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp [hf, Lynx.Term.true, any_spine_encode d f m.trees hv.1, SkewList.anyM]
  · simp [hf, Lynx.Term.false]

theorem any_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) : ∀ (xs : List Lynx.Term),
    Erlang.lists.«any_1/2» d f (encodeList xs) = boolTerm <$> xs.anyM (pd d f)
  | [] => by
    rw [Erlang.lists.«any_1/2».eq_def]
    simp [encodeList, encodeListOnto, List.anyM_nil, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map,
      Except.map, pure, Except.pure]
    try rfl
  | x :: xs => by
    have ih := any_1_link d f xs
    simp only [encodeList] at ih
    rw [Erlang.lists.«any_1/2».eq_def]
    simp only [encodeList, encodeListOnto, List.anyM_cons, pd, call1, bind, Except.bind]
    cases Lynx.Dispatcher.pure d f #[x] with
    | error e => rfl
    | ok v =>
      simp only []
      split
      · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
      · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
      · next _ h1 h2 => rw [caseBool_other _ h1 h2]; rfl

theorem any_link (d : Lynx.Dispatcher) (f : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«any/2» d f (encodeList xs) =
      if isFun f 1 then boolTerm <$> xs.anyM (pd d f) else .error fcError := by
  simp only [Erlang.lists.«any/2», is_function_1, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 1
  · simp only [hf, if_true, Lynx.Term.true]
    cases xs with
    | nil =>
      simp [encodeList, encodeListOnto, List.anyM_nil, boolTerm, Functor.map, Except.map, pure, Except.pure,
        Lynx.Term.true, Lynx.Term.false]
      try rfl
    | cons x xs =>
      have ih := any_1_link d f xs
      simp only [encodeList] at ih
      simp only [encodeList, encodeListOnto, List.anyM_cons, pd, call1, bind, Except.bind]
      cases Lynx.Dispatcher.pure d f #[x] with
      | error e => rfl
      | ok v =>
        simp only []
        split
        · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
        · simp [caseBool, ih, boolTerm, Lynx.Term.true, Lynx.Term.false, Functor.map, Except.map, pure, Except.pure]
        · next _ h1 h2 => rw [caseBool_other _ h1 h2]; rfl
  · simp [hf, Lynx.Term.false]

theorem any_agrees (d : Lynx.Dispatcher) (f : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«any/2» d f (encode m) = Erlang.lists.«any/2» d f (encodeList m.toList) := by
  rw [any_refines d f m hv, any_link, SkewList.anyM_order]

end SkewProofs
