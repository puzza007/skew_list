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

end SkewProofs
