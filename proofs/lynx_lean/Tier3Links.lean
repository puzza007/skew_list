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

end SkewProofs
