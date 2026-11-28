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

/-! ### sublist and split -/

/-- The state the prefix walk returns after a list of elements. -/
abbrev takeL (xs : List Lynx.Term) (k : Nat) (acc : List Lynx.Term) : Nat × List Lynx.Term :=
  xs.foldl (fun st x => takeStep x st) (k, acc)

theorem take_tree_encode : ∀ (t : Tree Lynx.Term) (w k : Nat) (acc : List Lynx.Term), t.Shaped w →
    Erlang.skew_list.«take_tree/4» (.integer k) (.integer w) (encodeTree t) (encodeList acc) =
      .ok (.tuple #[.integer ((takeL t.toList k acc).1 : Nat), encodeList (takeL t.toList k acc).2])
  | t, w, 0, acc, _ => by
    rw [Erlang.skew_list.«take_tree/4».eq_def]
    simp [takeL, foldl_takeStep]
  | .leaf x, w, k + 1, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«take_tree/4».eq_def]
    simp only [encodeTree]
    split
    · next heq => injection heq with h1; omega
    · simp [takeL, Tree.toList, takeStep, encodeList, encodeListOnto]
    all_goals exact (‹Lynx.Term.integer ((1 : Nat) : Int) = Lynx.Term.integer 1 → False› rfl).elim
  | .node x l r, w, k + 1, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    rw [Erlang.skew_list.«take_tree/4».eq_def]
    simp only [encodeTree]
    split
    · next heq => injection heq with h1; omega
    · next _ _ _ heq _ => injection heq with h1; omega
    · next _ _ _ vx vl vr htup _ _ =>
      cases htup
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      have hk : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      have hcons : Lynx.Term.cons x (encodeList acc) = encodeList (x :: acc) := rfl
      simp only [bind, Except.bind, Erlang.erlang.«-/2_integers», hk, hd, hcons,
        take_tree_encode l (w / 2) k (x :: acc) hl]
      rw [take_tree_encode r (w / 2) _ _ hr]
      simp only [takeL, Tree.toList, List.foldl_cons, List.foldl_append]
      rfl
    · exact (‹∀ (vX vL vR : Lynx.Term), Lynx.Term.tuple #[x, encodeTree l, encodeTree r] =
          Lynx.Term.tuple ⟨[vX, vL, vR]⟩ → False› _ _ _ rfl).elim

theorem take_trees_encode : ∀ (ts : List (Nat × Tree Lynx.Term)) (k : Nat) (acc : List Lynx.Term),
    (∀ p ∈ ts, p.2.Shaped p.1) →
    Erlang.skew_list.«take_trees/3» (.integer k) (encodeSpine ts) (encodeList acc) =
      .ok (encodeList (takeL (ts.flatMap (fun p => p.2.toList)) k acc).2)
  | ts, 0, acc, _ => by
    rw [Erlang.skew_list.«take_trees/3».eq_def]
    simp [takeL, foldl_takeStep]
  | [], k + 1, acc, _ => by
    rw [Erlang.skew_list.«take_trees/3».eq_def]
    simp only [encodeSpine]
    rfl
  | (w, t) :: rest, k + 1, acc, hs => by
    rw [Erlang.skew_list.«take_trees/3».eq_def]
    simp only [encodeSpine, take_tree_encode t w (k + 1) acc (hs (w, t) (by simp)), bind, Except.bind]
    rw [take_trees_encode rest _ _ (fun p hp => hs p (by simp [hp]))]
    simp only [takeL, List.flatMap_cons, List.foldl_append]

/-- The prefix `skew_list:sublist/2` and `split/2` collect, last first. -/
theorem take_encode (m : SkewList Lynx.Term) (hv : m.Valid) (k : Nat) :
    Erlang.skew_list.«take_trees/3» (.integer k) (encodeSpine m.trees) .nil =
      .ok (encodeList (m.toList.take k).reverse) := by
  have := take_trees_encode m.trees k [] hv.1
  simp only [takeL, foldl_takeStep, List.append_nil] at this
  exact this

/-- `from_list_rev/2` of the reversed prefix, onto an empty skew list. -/
theorem prefix_encode (m : SkewList Lynx.Term) (hv : m.Valid) (k : Nat) :
    (do
        let a ← Erlang.skew_list.«take_trees/3» (.integer k) (encodeSpine m.trees) .nil
        let b ← Erlang.skew_list.«new/0»
        Erlang.skew_list.«from_list_rev/2» a b) =
      .ok (encode (SkewList.fromList (m.toList.take k))) := by
  simp only [take_encode m hv k, bind, Except.bind, new_refines, from_list_rev_encode]
  rw [show List.foldl (fun s x => SkewList.cons x s) SkewList.new (m.toList.take k).reverse =
      SkewList.consAll (m.toList.take k).reverse SkewList.new from rfl, SkewList.consAll_eq_foldr]
  rfl

/-- `lists:sublist/2`'s result on Lean lists. -/
def sub2 (xs : List Lynx.Term) (l : Lynx.Term) : Except Lynx.Exception (List Lynx.Term) :=
  match l with
  | .integer n => if 0 ≤ n then .ok (xs.take n.toNat) else .error fcError
  | _ => .error fcError

theorem sublist2_refines (m : SkewList Lynx.Term) (hv : m.Valid) (l : Lynx.Term) :
    Erlang.skew_list.«sublist/2» (encode m) l = (fun r => encode (SkewList.fromList r)) <$> sub2 m.toList l := by
  cases l with
  | integer n =>
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k := ⟨n.toNat, by omega⟩
      have hp := prefix_encode m hv k
      simp only [Erlang.skew_list.«sublist/2», encode, Lynx.Except.guard, Erlang.erlang.«>=/2_integers»,
        bind, Except.bind] at hp ⊢
      simp [hn, Erlang.erlang.«and/2», Lynx.Term.true, sub2, hp, Functor.map, Except.map]
    · simp [Erlang.skew_list.«sublist/2», encode, Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hn,
        Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub2, bind, Except.bind, Functor.map,
        Except.map]
  | _ => simp [Erlang.skew_list.«sublist/2», encode, sub2, Functor.map, Except.map]

theorem sublist_2_link : ∀ (xs : List Lynx.Term) (n : Int),
    Erlang.lists.«sublist_2/2» (encodeList xs) (.integer n) = encodeList <$> sub2 xs (.integer n)
  | [], n => by
    rw [Erlang.lists.«sublist_2/2».eq_def]
    by_cases h0 : n = 0
    · subst h0; simp [encodeList, encodeListOnto, sub2, Functor.map, Except.map]
    · by_cases hp : 0 < n
      · simp [encodeList, encodeListOnto, sub2, h0, Lynx.Except.guard, Erlang.erlang.«is_list/1»,
          Erlang.erlang.«>/2_integers», hp, Erlang.erlang.«and/2», Lynx.Term.true, bind, Except.bind,
          Functor.map, Except.map, show (0 : Int) ≤ n by omega]
      · simp [encodeList, encodeListOnto, sub2, h0, Lynx.Except.guard, Erlang.erlang.«is_list/1»,
          Erlang.erlang.«>/2_integers», hp, Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false,
          bind, Except.bind, Functor.map, Except.map, show ¬ (0 : Int) ≤ n by omega]
  | x :: xs, n => by
    have ih := sublist_2_link xs (n - 1)
    simp only [encodeList] at ih
    rw [Erlang.lists.«sublist_2/2».eq_def]
    by_cases hp : 0 < n
    · simp only [encodeList, encodeListOnto, Lynx.Except.guard, Erlang.erlang.«>/2_integers», hp, if_true,
        Lynx.Term.true, bind, Except.bind, Erlang.erlang.«-/2_integers», ih]
      simp only [sub2, show (0 : Int) ≤ n - 1 by omega, show (0 : Int) ≤ n by omega, if_true, Functor.map,
        Except.map]
      rw [show n.toNat = (n - 1).toNat + 1 by omega, List.take_succ_cons]
      rfl
    · by_cases h0 : n = 0
      · subst h0
        simp [encodeList, encodeListOnto, Lynx.Except.guard, Erlang.erlang.«>/2_integers», Lynx.Term.false,
          sub2, Functor.map, Except.map]
      · simp [encodeList, encodeListOnto, Lynx.Except.guard, Erlang.erlang.«>/2_integers», hp, h0,
          Lynx.Term.false, Lynx.Term.true, Erlang.erlang.«is_list/1», Erlang.erlang.«and/2», sub2, bind,
          Except.bind, Functor.map, Except.map, show ¬ (0 : Int) ≤ n by omega]

theorem is_list_encodeList (xs : List Lynx.Term) :
    Erlang.erlang.«is_list/1» (encodeList xs) = .ok Lynx.Term.true := by
  cases xs <;> rfl

theorem sublist2_link (xs : List Lynx.Term) (l : Lynx.Term) :
    Erlang.lists.«sublist/2» (encodeList xs) l = encodeList <$> sub2 xs l := by
  cases l with
  | integer n =>
    simp only [Erlang.lists.«sublist/2», is_list_encodeList, Lynx.Except.guard, bind, Except.bind,
      Erlang.erlang.«and/2», Lynx.Term.true]
    exact sublist_2_link xs n
  | _ => simp [Erlang.lists.«sublist/2», sub2, Functor.map, Except.map]

/-- Both sides return lists with the same elements (the skew one canonical),
or both raise the same exception. -/
theorem sub_agrees (xs : List Lynx.Term) (e : Except Lynx.Exception (List Lynx.Term))
    (skew lists : Except Lynx.Exception Lynx.Term)
    (hs : skew = (fun r => encode (SkewList.fromList r)) <$> e) (hl : lists = encodeList <$> e) :
    (∃ r, skew = .ok (encode (SkewList.fromList r)) ∧ lists = .ok (encodeList r)) ∨
      (∃ x, skew = .error x ∧ lists = .error x) := by
  subst hs hl
  cases e with
  | ok r => exact Or.inl ⟨r, rfl, rfl⟩
  | error x => exact Or.inr ⟨x, rfl, rfl⟩

/-- `lists:sublist/3`'s result on Lean lists. -/
def sub3 (xs : List Lynx.Term) (s l : Lynx.Term) : Except Lynx.Exception (List Lynx.Term) :=
  match s with
  | .integer s =>
    if 1 ≤ s then (if (xs.length : Int) < s - 1 then .ok [] else sub2 (xs.drop (s - 1).toNat) l)
    else .error fcError
  | _ => .error fcError

theorem sublist3_refines (m : SkewList Lynx.Term) (hv : m.Valid) (s l : Lynx.Term) :
    Erlang.skew_list.«sublist/3» (encode m) s l = (fun r => encode (SkewList.fromList r)) <$> sub3 m.toList s l := by
  have hlen := SkewList.length_correct hv
  cases s with
  | integer s =>
    by_cases hs : 1 ≤ s
    · simp only [Erlang.skew_list.«sublist/3», encode, Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hs,
        if_true, Erlang.erlang.«and/2», Lynx.Term.true, bind, Except.bind, Erlang.erlang.«-/2_integers»]
      simp only [Erlang.skew_list.«sublist_from/3», Lynx.Except.guard, Erlang.erlang.«>/2_integers», sub3, hs,
        if_true]
      by_cases hp : (m.toList.length : Int) < s - 1
      · rw [if_pos (show (m.len : Int) < s - 1 by omega), if_pos hp]
        rfl
      · rw [if_neg (show ¬ (m.len : Int) < s - 1 by omega), if_neg hp]
        obtain ⟨m', hm', hv', hl'⟩ := SkewList.nthtail_spec hv (n := s - 1) (by omega) (by omega)
        have ht := nthtail_refines (.integer (s - 1)) m hv
        simp only [hm', Except.map, Except.mapError] at ht
        simp only [Lynx.Term.false]
        rw [show Lynx.Term.tuple #[Lynx.Term.atom "skew_list", Lynx.Term.integer ↑m.len, encodeSpine m.trees] =
          encode m from rfl, ht]
        simp [sublist2_refines m' hv' l, hl', bind, Except.bind]
        rfl
    · simp [Erlang.skew_list.«sublist/3», encode, Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hs,
        Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, bind, Except.bind, Functor.map, Except.map]
  | _ => simp [Erlang.skew_list.«sublist/3», encode, sub3, Functor.map, Except.map]

theorem is_list_nil : Erlang.erlang.«is_list/1» Lynx.Term.nil = .ok Lynx.Term.true := rfl

theorem is_list_cons (x t : Lynx.Term) : Erlang.erlang.«is_list/1» (.cons x t) = .ok Lynx.Term.true := rfl

theorem sublist3_link : ∀ (xs : List Lynx.Term) (s l : Lynx.Term),
    Erlang.lists.«sublist/3» (encodeList xs) s l = encodeList <$> sub3 xs s l := by
  intro xs s l
  induction xs generalizing s with
  | nil =>
    cases s with
    | integer s =>
      by_cases h1 : s = 1
      · subst h1
        cases l with
        | integer n =>
          have hs2 := sublist2_link [] (.integer n)
          simp only [encodeList, encodeListOnto] at hs2
          by_cases hn : 0 ≤ n
          · simp [Erlang.lists.«sublist/3», hs2, Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, hn]
          · simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, hn]
        | _ => simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto]
      · by_cases h2 : 2 ≤ s
        · simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, h1, h2, show (1 : Int) ≤ s by omega, show (1 : Int) < s by omega]
        · simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, h1, h2, show ¬ (1 : Int) ≤ s by omega]
    | _ => simp [Erlang.lists.«sublist/3», sub3, Functor.map, Except.map, encodeList, encodeListOnto]
  | cons x xs ih =>
    have h0 : ¬ ((xs.length : Int) + 1 < 0) := by omega
    cases s with
    | integer s =>
      by_cases h1 : s = 1
      · subst h1
        cases l with
        | integer n =>
          have hs2 := sublist2_link (x :: xs) (.integer n)
          simp only [encodeList, encodeListOnto] at hs2
          by_cases hn : 0 ≤ n
          · simp [Erlang.lists.«sublist/3», hs2, Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, hn, h0]
          · simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, hn, h0]
        | _ => simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, h0]
      · by_cases h2 : 2 ≤ s
        · have := ih (.integer (s - 1))
          simp only [encodeList] at this
          rw [Erlang.lists.«sublist/3».eq_def]
          simp only [encodeList, encodeListOnto]
          split
          · next heq => injection heq with h; exact absurd h h1
          · simp only [Lynx.Except.guard, Erlang.erlang.«>=/2_integers», h2, if_true, Erlang.erlang.«and/2»,
              Lynx.Term.true, bind, Except.bind, Erlang.erlang.«-/2_integers», this]
            simp only [sub3, show (1 : Int) ≤ s - 1 by omega, show (1 : Int) ≤ s by omega, if_true,
              List.length_cons]
            by_cases hp : (xs.length : Int) < s - 1 - 1
            · rw [if_pos hp, if_pos (show ((xs.length + 1 : Nat) : Int) < s - 1 by omega)]
              rfl
            · rw [if_neg hp, if_neg (show ¬ ((xs.length + 1 : Nat) : Int) < s - 1 by omega),
                show (s - 1).toNat = (s - 1 - 1).toNat + 1 by omega, List.drop_succ_cons]
              rfl
        · simp [Erlang.lists.«sublist/3», Lynx.Except.guard, Lynx.Except.tryWith, is_list_nil, is_list_cons, Erlang.erlang.«>=/2_integers», Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, sub3, sub2, bind, Except.bind, Functor.map, Except.map, encodeList, encodeListOnto, h1, h2, show ¬ (1 : Int) ≤ s by omega]
    | _ => simp [Erlang.lists.«sublist/3», sub3, Functor.map, Except.map, encodeList, encodeListOnto]

theorem split3_link : ∀ (xs : List Lynx.Term) (k : Nat) (r : List Lynx.Term),
    Erlang.lists.«split/3» (.integer k) (encodeList xs) (encodeList r) =
      if k ≤ xs.length then .ok (.tuple #[encodeList (r.reverse ++ xs.take k), encodeList (xs.drop k)])
      else .ok (.atom "badarg")
  | xs, 0, r => by
    rw [Erlang.lists.«split/3».eq_def]
    have := lists_reverse2_encode r .nil
    simp only [show encodeListOnto r.reverse .nil = encodeList r.reverse from rfl] at this
    simp [this, bind, Except.bind]
  | [], k + 1, r => by
    rw [if_neg (by simp), Erlang.lists.«split/3».eq_def]
    simp only [encodeList, encodeListOnto]
    rfl
  | x :: xs, k + 1, r => by
    have ih := split3_link xs k (x :: r)
    simp only [encodeList, encodeListOnto] at ih
    have hk : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    by_cases hl : k ≤ xs.length
    · rw [if_pos (by simp; omega), Erlang.lists.«split/3».eq_def]
      simp only [encodeList, encodeListOnto]
      simp only [bind, Except.bind, Erlang.erlang.«-/2_integers», hk, ih, if_pos hl]
      simp [List.take_succ_cons, List.drop_succ_cons, encodeListOnto_append, encodeListOnto]
    · rw [if_neg (by simp; omega), Erlang.lists.«split/3».eq_def]
      simp only [encodeList, encodeListOnto]
      simp only [bind, Except.bind, Erlang.erlang.«-/2_integers», hk, ih, if_neg hl]

theorem split_link (n : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«split/2» n (encodeList xs) =
      match n with
      | .integer k =>
        if 0 ≤ k ∧ k ≤ xs.length then
          .ok (.tuple #[encodeList (xs.take k.toNat), encodeList (xs.drop k.toNat)])
        else .error (.error (.atom "badarg"))
      | _ => .error (.error (.atom "badarg")) := by
  cases n with
  | integer k =>
    by_cases hk : 0 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j := ⟨k.toNat, by omega⟩
      have h3 := split3_link xs j []
      simp only [List.reverse_nil, List.nil_append, show encodeList [] = Lynx.Term.nil from rfl] at h3
      simp only [Erlang.lists.«split/2», Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«>=/2_integers»,
        is_list_encodeList, Erlang.erlang.«and/2», Lynx.Term.true, bind, Except.bind, h3]
      by_cases hl : j ≤ xs.length
      · simp [hl, Int.toNat_natCast]
      · simp [hl, Erlang.erlang.«error/2», show ¬ ((j : Int) ≤ xs.length) by omega]
    · simp [Erlang.lists.«split/2», Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«>=/2_integers», hk,
        is_list_encodeList, Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, bind, Except.bind,
        Erlang.erlang.«error/2»]
  | _ => simp [Erlang.lists.«split/2», Erlang.erlang.«error/2»]

/-- `split/2` on both sides: the same prefix and suffix elements (both skew
results valid), or both raise `badarg`. -/
theorem split_agrees (m : SkewList Lynx.Term) (hv : m.Valid) (n : Lynx.Term) :
    (∃ k : Nat, ∃ m' : SkewList Lynx.Term, m'.Valid ∧ m'.toList = m.toList.drop k ∧
        Erlang.skew_list.«split/2» n (encode m) =
          .ok (.tuple #[encode (SkewList.fromList (m.toList.take k)), encode m']) ∧
        Erlang.lists.«split/2» n (encodeList m.toList) =
          .ok (.tuple #[encodeList (m.toList.take k), encodeList (m.toList.drop k)])) ∨
      (Erlang.skew_list.«split/2» n (encode m) = .error (.error (.atom "badarg")) ∧
        Erlang.lists.«split/2» n (encodeList m.toList) = .error (.error (.atom "badarg"))) := by
  have hlen := SkewList.length_correct hv
  rw [split_link]
  cases n with
  | integer k =>
    by_cases hk : 0 ≤ k ∧ k ≤ m.len
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j := ⟨k.toNat, by omega⟩
      obtain ⟨m', hm', hv', hl'⟩ := SkewList.nthtail_spec hv (n := (j : Int)) (by omega) (by omega)
      have ht := nthtail_refines (.integer j) m hv
      simp only [hm', Except.map, Except.mapError] at ht
      refine Or.inl ⟨j, m', hv', by simpa using hl', ?_, by simp [hk, ← hlen]⟩
      have hp := prefix_encode m hv j
      simp only [bind, Except.bind] at hp
      simp only [Erlang.skew_list.«split/2», Lynx.Except.guard, Lynx.Except.tryWith, encode,
        Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», hk, Erlang.erlang.«and/2», Lynx.Term.true,
        bind, Except.bind]
      simp only [show (0 : Int) ≤ j from by omega, show (j : Int) ≤ m.len from hk.2, if_true]
      rw [show Lynx.Term.tuple #[Lynx.Term.atom "skew_list", Lynx.Term.integer ↑m.len, encodeSpine m.trees] =
        encode m from rfl]
      simp only [take_encode m hv j, new_refines, from_list_rev_encode, ht]
      rw [show List.foldl (fun s x => SkewList.cons x s) SkewList.new (m.toList.take j).reverse =
          SkewList.consAll (m.toList.take j).reverse SkewList.new from rfl, SkewList.consAll_eq_foldr]
      rfl
    · refine Or.inr ⟨?_, by simp [show ¬ (0 ≤ k ∧ k ≤ (m.toList.length : Int)) by omega]⟩
      by_cases h0 : 0 ≤ k
      · simp [Erlang.skew_list.«split/2», Lynx.Except.guard, Lynx.Except.tryWith, encode,
          Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», h0, show ¬ k ≤ m.len by omega,
          Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, bind, Except.bind]
      · by_cases h1 : k ≤ m.len <;>
        simp [Erlang.skew_list.«split/2», Lynx.Except.guard, Lynx.Except.tryWith, encode,
          Erlang.erlang.«>=/2_integers», Erlang.erlang.«=</2_integers», h0, h1, Erlang.erlang.«and/2»,
          Lynx.Term.true, Lynx.Term.false, bind, Except.bind]
  | _ => exact Or.inr ⟨by simp [Erlang.skew_list.«split/2», encode], rfl⟩

theorem sub2_error (xs : List Lynx.Term) (l : Lynx.Term) (x : Lynx.Exception) (h : sub2 xs l = .error x) :
    x = fcError := by
  unfold sub2 at h
  split at h
  · split at h <;> (cases h; try rfl)
  · cases h; rfl

theorem sub3_error (xs : List Lynx.Term) (s l : Lynx.Term) (x : Lynx.Exception) (h : sub3 xs s l = .error x) :
    x = fcError := by
  unfold sub3 at h
  split at h
  · split at h
    · split at h
      · cases h
      · exact sub2_error _ _ _ h
    · cases h; rfl
  · cases h; rfl

/-! ### duplicate -/

theorem dup_tree_one (x : Lynx.Term) : Erlang.skew_list.«dup_tree/2» (.integer 1) x = .ok x := by
  rw [Erlang.skew_list.«dup_tree/2».eq_def]; rfl

theorem dup_tree_big (w : Int) (hw : w ≠ 1) (x : Lynx.Term) :
    Erlang.skew_list.«dup_tree/2» (.integer w) x =
      (do
        let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let t ← Erlang.skew_list.«dup_tree/2» h x
        pure (.tuple #[x, t, t])) := by
  rw [Erlang.skew_list.«dup_tree/2».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hw
  · rfl

theorem dup_tree_encode (x : Lynx.Term) (w : Nat) (hp : Perfect w) :
    Erlang.skew_list.«dup_tree/2» (.integer w) x = .ok (encodeTree (Tree.dupW w x)) := by
  have h1 := perfect_pos hp
  by_cases hw : w = 1
  · subst hw
    rw [Tree.dupW, if_pos (Nat.le_refl 1)]
    exact dup_tree_one x
  · have hh := perfect_half hp (by omega)
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    rw [dup_tree_big w (by omega) x]
    simp only [bind, Except.bind, hd, dup_tree_encode x (w / 2) hh]
    conv => rhs; rw [Tree.dupW, if_neg (by omega)]
    rfl
termination_by w
decreasing_by omega

theorem top_size_encode (n w : Nat) :
    Erlang.skew_list.«top_size/2» (.integer n) (.integer w) = .ok (.integer (topSize n w)) := by
  rw [Erlang.skew_list.«top_size/2».eq_def]
  have hm : (2 : Int) * w + 1 = ((2 * w + 1 : Nat) : Int) := by omega
  simp only [Lynx.Except.guard, Lynx.Except.tryWith, bind, Except.bind, Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«=</2_integers», hm]
  by_cases h : 2 * w + 1 ≤ n
  · rw [if_pos (by omega), topSize, if_pos h]
    simp only [Lynx.Term.true]
    exact top_size_encode n (2 * w + 1)
  · rw [if_neg (by omega), topSize, if_neg h]
    rfl
termination_by n - w
decreasing_by omega

theorem dup_spine_zero (w x acc : Lynx.Term) :
    Erlang.skew_list.«dup_spine/4» (.integer 0) w x acc = .ok acc := by
  rw [Erlang.skew_list.«dup_spine/4».eq_def]; rfl

theorem dup_spine_pos (n : Int) (hn : n ≠ 0) (w x acc : Lynx.Term) :
    Erlang.skew_list.«dup_spine/4» (.integer n) w x acc =
      Lynx.Except.guard (Erlang.erlang.«=</2» w (.integer n))
        (fun _ => do
          let d ← Erlang.erlang.«-/2» (.integer n) w
          let t ← Erlang.skew_list.«dup_tree/2» w x
          Erlang.skew_list.«dup_spine/4» d w x (.cons (.tuple #[w, t]) acc))
        (fun _ => do
          let h ← Erlang.erlang.«div/2» w (.integer 2)
          Erlang.skew_list.«dup_spine/4» (.integer n) h x acc) := by
  rw [Erlang.skew_list.«dup_spine/4».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hn
  · rfl

theorem dup_spine_encode (x : Lynx.Term) (n w : Nat) (acc : List (Nat × Tree Lynx.Term))
    (hw : n = 0 ∨ (Perfect w ∧ n < 2 * w + 1)) :
    Erlang.skew_list.«dup_spine/4» (.integer n) (.integer w) x (encodeSpine acc) =
      .ok (encodeSpine (dupSpine x n w acc)) := by
  by_cases hn : n = 0
  · subst hn
    rw [dupSpine, if_pos rfl]
    exact dup_spine_zero _ _ _
  · obtain ⟨hp, hlt⟩ := hw.resolve_left hn
    have h1 := perfect_pos hp
    rw [dup_spine_pos n (by omega)]
    simp only [Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«=</2_integers»]
    by_cases hle : w ≤ n
    · rw [if_pos (by omega)]
      have hsub : (n : Int) - w = ((n - w : Nat) : Int) := by omega
      simp only [Lynx.Term.true, bind, Except.bind, Erlang.erlang.«-/2_integers», hsub, dup_tree_encode x w hp]
      rw [show Lynx.Term.cons (Lynx.Term.tuple #[Lynx.Term.integer ↑w, encodeTree (Tree.dupW w x)])
          (encodeSpine acc) = encodeSpine ((w, Tree.dupW w x) :: acc) from rfl,
        dup_spine_encode x (n - w) w _
          (if h : n - w = 0 then Or.inl h else Or.inr ⟨hp, by omega⟩)]
      conv => rhs; rw [dupSpine, if_neg hn, if_neg (by omega), if_pos hle]
    · rw [if_neg (by omega)]
      have hh := perfect_half hp (by omega)
      have hodd := perfect_odd hp
      have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
      rw [natCast_div2] at hd
      simp only [Lynx.Term.false, bind, Except.bind, hd]
      rw [dup_spine_encode x n (w / 2) acc (Or.inr ⟨hh, by omega⟩)]
      conv => rhs; rw [dupSpine, if_neg hn, if_neg (by omega), if_neg hle]
      rfl
termination_by 2 * n + w
decreasing_by all_goals omega

theorem duplicate_refines (n x : Lynx.Term) :
    Erlang.skew_list.«duplicate/2» n x =
      match n with
      | .integer k => if 0 ≤ k then .ok (encode (SkewList.duplicate k.toNat x)) else .error fcError
      | _ => .error fcError := by
  cases n with
  | integer k =>
    by_cases hk : 0 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j := ⟨k.toNat, by omega⟩
      obtain ⟨hp, hlt⟩ := topSize_spec j 1 perfect_one
      have hs := dup_spine_encode x j (topSize j 1) []
        (if h : j = 0 then Or.inl h else Or.inr ⟨hp, hlt⟩)
      simp only [show encodeSpine ([] : List (Nat × Tree Lynx.Term)) = Lynx.Term.nil from rfl] at hs
      have ht : Erlang.skew_list.«top_size/2» (.integer j) (.integer 1) = .ok (.integer (topSize j 1)) :=
        top_size_encode j 1
      simp only [Erlang.skew_list.«duplicate/2», Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hk, if_true,
        Erlang.erlang.«and/2», Lynx.Term.true, bind, Except.bind, ht, hs]
      simp [encode, SkewList.duplicate]
    · simp [Erlang.skew_list.«duplicate/2», Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hk,
        Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, bind, Except.bind]
  | _ => simp [Erlang.skew_list.«duplicate/2»]

theorem duplicate3_zero (x l : Lynx.Term) : Erlang.lists.«duplicate/3» (.integer 0) x l = .ok l := by
  rw [Erlang.lists.«duplicate/3».eq_def]; rfl

theorem duplicate3_pos (n : Int) (hn : n ≠ 0) (x l : Lynx.Term) :
    Erlang.lists.«duplicate/3» (.integer n) x l =
      (do
        let d ← Erlang.erlang.«-/2» (.integer n) (.integer 1)
        Erlang.lists.«duplicate/3» d x (.cons x l)) := by
  rw [Erlang.lists.«duplicate/3».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hn
  · rfl

theorem duplicate3_link (x : Lynx.Term) : ∀ (k : Nat) (acc : List Lynx.Term),
    Erlang.lists.«duplicate/3» (.integer k) x (encodeList acc) = .ok (encodeList (List.replicate k x ++ acc))
  | 0, acc => duplicate3_zero _ _
  | k + 1, acc => by
    rw [duplicate3_pos _ (by omega)]
    have hk : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    simp only [bind, Except.bind, Erlang.erlang.«-/2_integers», hk]
    rw [show Lynx.Term.cons x (encodeList acc) = encodeList (x :: acc) from rfl, duplicate3_link x k (x :: acc)]
    simp [List.replicate_succ', List.append_assoc]

theorem duplicate_link (n x : Lynx.Term) :
    Erlang.lists.«duplicate/2» n x =
      match n with
      | .integer k => if 0 ≤ k then .ok (encodeList (List.replicate k.toNat x)) else .error fcError
      | _ => .error fcError := by
  cases n with
  | integer k =>
    by_cases hk : 0 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j := ⟨k.toNat, by omega⟩
      have := duplicate3_link x j []
      simp only [List.append_nil, show encodeList [] = Lynx.Term.nil from rfl] at this
      simp [Erlang.lists.«duplicate/2», Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hk,
        Erlang.erlang.«and/2», Lynx.Term.true, bind, Except.bind, this]
    · simp [Erlang.lists.«duplicate/2», Lynx.Except.guard, Erlang.erlang.«>=/2_integers», hk,
        Erlang.erlang.«and/2», Lynx.Term.true, Lynx.Term.false, bind, Except.bind]
  | _ => simp [Erlang.lists.«duplicate/2»]

end SkewProofs
