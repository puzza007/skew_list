namespace SkewProofs

open SkewModel

/-! Refinement lemmas: each translated `Erlang.skew_list` export on encoded
arguments equals the encoded model result. -/

theorem new_refines : Erlang.skew_list.«new/0» = .ok (encode SkewModel.SkewList.new) := rfl

theorem cons_refines (x : Lynx.Term) (m : SkewList Lynx.Term) :
    Erlang.skew_list.«cons/2» x (encode m) = .ok (encode (SkewList.cons x m)) := by
  rcases m with ⟨n, ts⟩
  match ts with
  | (w1, t1) :: (w2, t2) :: rest =>
    by_cases h : w1 = w2
    · subst h
      simp [Erlang.skew_list.«cons/2», encode, encodeSpine, SkewList.cons, SkewList.consTrees,
        Lynx.Except.guard, Lynx.Except.tryWith, encodeTree, bind, Except.bind]
    · have h' : (w2 : Int) ≠ w1 := by omega
      simp [Erlang.skew_list.«cons/2», encode, encodeSpine, SkewList.cons, SkewList.consTrees,
        Lynx.Except.guard, Lynx.Except.tryWith, encodeTree, bind, Except.bind, h, h']
  | [] => simp [Erlang.skew_list.«cons/2», encode, encodeSpine, SkewList.cons, SkewList.consTrees, encodeTree]
  | [(w, t)] => simp [Erlang.skew_list.«cons/2», encode, encodeSpine, SkewList.cons, SkewList.consTrees, encodeTree]

theorem length_refines (m : SkewList Lynx.Term) :
    Erlang.skew_list.«length/1» (encode m) = .ok (.integer m.len) := rfl

theorem hd_refines (m : SkewList Lynx.Term) (hs : ∀ p ∈ m.trees, p.2.Shaped p.1) :
    Erlang.skew_list.«hd/1» (encode m) = m.hd.mapError encodeError := by
  rcases m with ⟨n, ts⟩
  match ts, hs with
  | [], _ => rfl
  | (w, .leaf x) :: rest, hs =>
    have hw : w = 1 := Tree.shaped_leaf.mp (hs _ List.mem_cons_self)
    subst hw
    rfl
  | (w, .node x l r) :: rest, hs =>
    have hw := Tree.shaped_node.mp (hs _ List.mem_cons_self)
    have : (w : Int) ≠ 1 := by omega
    simp [Erlang.skew_list.«hd/1», encode, encodeSpine, encodeTree, SkewList.hd, this,
      Except.mapError]

theorem tl_refines (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«tl/1» (encode m) = (m.tl.map encode).mapError encodeError := by
  rcases m with ⟨n, ts⟩
  obtain ⟨hs, _, hlen⟩ := hv
  match ts, hs, hlen with
  | [], _, _ => rfl
  | (w, .leaf x) :: rest, hs, hlen =>
    have hw : w = 1 := Tree.shaped_leaf.mp (hs _ List.mem_cons_self)
    subst hw
    simp at hlen
    simp [Erlang.skew_list.«tl/1», encode, encodeSpine, SkewList.tl, SkewList.tlTrees,
      Except.mapError, Except.map, bind, Except.bind]
    omega
  | (w, .node x l r) :: rest, hs, hlen =>
    have hw := Tree.shaped_node.mp (hs _ List.mem_cons_self)
    simp at hlen
    have : (w : Int) ≠ 1 := by omega
    simp [Erlang.skew_list.«tl/1», encode, encodeSpine, encodeTree, SkewList.tl, SkewList.tlTrees,
      Except.mapError, Except.map, bind, Except.bind, this,
      Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)]
    omega

theorem to_list_tree_encode :
    ∀ (t : Tree Lynx.Term) (w : Nat) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list.«to_list_tree/3» (.integer w) (encodeTree t) acc =
        .ok (encodeListOnto t.toList acc)
  | .leaf x, w, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    simp [Erlang.skew_list.«to_list_tree/3», encodeTree, encodeListOnto, Tree.toList]
  | .node x l r, w, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hdiv := natCast_div2 w
    have il := to_list_tree_encode l (w / 2)
    have ir := to_list_tree_encode r (w / 2)
    rw [Erlang.skew_list.«to_list_tree/3».eq_def]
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

theorem to_list_spine_encode :
    ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«to_list_spine/1» (encodeSpine ts) = .ok (encodeList (flat ts))
  | [], _ => rfl
  | (w, t) :: rest, hs => by
    have ih := to_list_spine_encode rest (fun p hp => hs p (by simp [hp]))
    have ht := to_list_tree_encode t w (encodeList (flat rest)) (hs (w, t) (by simp))
    rw [Erlang.skew_list.«to_list_spine/1».eq_def]
    simp only [encodeSpine]
    rw [ih]
    simp only [bind, Except.bind]
    rw [ht]
    simp only [flat, List.flatMap_cons, encodeList, encodeListOnto_append]

theorem to_list_refines (m : SkewList Lynx.Term) (hs : ∀ p ∈ m.trees, p.2.Shaped p.1) :
    Erlang.skew_list.«to_list/1» (encode m) = .ok (encodeList m.toList) := by
  simp only [Erlang.skew_list.«to_list/1», encode]
  exact to_list_spine_encode _ hs

theorem lists_reverse_encode : ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
    Erlang.skew_list.«lists_reverse/2» (encodeList xs) acc = .ok (encodeListOnto xs.reverse acc)
  | [], acc => rfl
  | x :: xs, acc => by
    rw [Erlang.skew_list.«lists_reverse/2».eq_def]
    simp only [encodeList, encodeListOnto]
    have := lists_reverse_encode xs (.cons x acc)
    simp only [encodeList] at this
    rw [this, List.reverse_cons, encodeListOnto_append]
    rfl

theorem from_list_rev_encode : ∀ (ys : List Lynx.Term) (m : SkewList Lynx.Term),
    Erlang.skew_list.«from_list_rev/2» (encodeList ys) (encode m) =
      .ok (encode (ys.foldl (fun s x => SkewList.cons x s) m))
  | [], m => rfl
  | y :: ys, m => by
    rw [Erlang.skew_list.«from_list_rev/2».eq_def]
    simp only [encodeList, encodeListOnto]
    have := from_list_rev_encode ys (SkewList.cons y m)
    simp only [encodeList] at this
    simp only [bind, Except.bind, cons_refines, this, List.foldl_cons]

theorem length_encodeList : ∀ (xs : List Lynx.Term),
    Erlang.erlang.«length/1» (encodeList xs) = .ok (.integer xs.length)
  | [] => rfl
  | x :: xs => by
    have := length_encodeList xs
    simp only [encodeList] at this
    simp [encodeList, encodeListOnto, Erlang.erlang.«length/1», this, bind, Except.bind]

theorem from_list_refines (xs : List Lynx.Term) :
    Erlang.skew_list.«from_list/1» (encodeList xs) = .ok (encode (SkewList.fromList xs)) := by
  have hlen := length_encodeList xs
  have hrev := lists_reverse_encode xs .nil
  have hfr := from_list_rev_encode xs.reverse SkewList.new
  rw [show encodeListOnto xs.reverse .nil = encodeList xs.reverse from rfl] at hrev
  simp only [Erlang.skew_list.«from_list/1», bind, Except.bind, hlen, hrev, new_refines, hfr]
  simp [SkewList.fromList, List.foldl_reverse]

end SkewProofs
