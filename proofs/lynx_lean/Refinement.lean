namespace SkewProofs

open SkewModel

/-! Refinement lemmas: each translated `Erlang.skew_list` export on encoded
arguments equals the encoded model result. -/

theorem new_refines : Erlang.skew_list.«new/0» = .ok (encode SkewModel.SkewList.new) := rfl

theorem cons_trees_encode (x : Lynx.Term) (ts : List (Nat × Tree Lynx.Term)) :
    Erlang.skew_list.«cons_trees/2» x (encodeSpine ts) = .ok (encodeSpine (SkewList.consTrees x ts)) := by
  match ts with
  | (w1, t1) :: (w2, t2) :: rest =>
    by_cases h : w1 = w2
    · subst h
      simp [Erlang.skew_list.«cons_trees/2», encodeSpine, SkewList.consTrees, Lynx.Except.guard,
        Lynx.Except.tryWith, encodeTree, bind, Except.bind]
      omega
    · have h' : (w2 : Int) ≠ w1 := by omega
      simp [Erlang.skew_list.«cons_trees/2», encodeSpine, SkewList.consTrees, Lynx.Except.guard,
        Lynx.Except.tryWith, encodeTree, bind, Except.bind, h, h']
  | [] => simp [Erlang.skew_list.«cons_trees/2», encodeSpine, SkewList.consTrees, encodeTree]
  | [(w, t)] => simp [Erlang.skew_list.«cons_trees/2», encodeSpine, SkewList.consTrees, encodeTree]

theorem cons_refines (x : Lynx.Term) (m : SkewList Lynx.Term) :
    Erlang.skew_list.«cons/2» x (encode m) = .ok (encode (SkewList.cons x m)) := by
  rcases m with ⟨n, ts⟩
  have hn : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
  simp only [Erlang.skew_list.«cons/2», encode, bind, Except.bind, Erlang.erlang.«+/2_integers», hn,
    cons_trees_encode]
  rfl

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

theorem reverse_onto_encode : ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
    Erlang.skew_list.«reverse_onto/2» (encodeList xs) acc = .ok (encodeListOnto xs.reverse acc)
  | [], acc => rfl
  | x :: xs, acc => by
    rw [Erlang.skew_list.«reverse_onto/2».eq_def]
    simp only [encodeList, encodeListOnto]
    have := reverse_onto_encode xs (.cons x acc)
    simp only [encodeList] at this
    rw [this, List.reverse_cons, encodeListOnto_append]
    rfl

theorem cons_all_encode : ∀ (ys : List Lynx.Term) (m : SkewList Lynx.Term),
    Erlang.skew_list.«cons_all/3» (encodeList ys) (.integer m.len) (encodeSpine m.trees) =
      .ok (encode (ys.foldl (fun s x => SkewList.cons x s) m))
  | [], m => by rw [Erlang.skew_list.«cons_all/3».eq_def]; rfl
  | y :: ys, m => by
    have := cons_all_encode ys (SkewList.cons y m)
    simp only [encodeList] at this
    rw [Erlang.skew_list.«cons_all/3».eq_def]
    have hn : ((m.len : Int) + 1) = ((m.len + 1 : Nat) : Int) := by omega
    simp only [encodeList, encodeListOnto, bind, Except.bind, Erlang.erlang.«+/2_integers», hn,
      cons_trees_encode, List.foldl_cons]
    exact this

theorem from_list_rev_encode (ys : List Lynx.Term) (m : SkewList Lynx.Term) :
    Erlang.skew_list.«from_list_rev/2» (encodeList ys) (encode m) =
      .ok (encode (ys.foldl (fun s x => SkewList.cons x s) m)) :=
  cons_all_encode ys m

theorem length_encodeList : ∀ (xs : List Lynx.Term),
    Erlang.erlang.«length/1» (encodeList xs) = .ok (.integer xs.length)
  | [] => rfl
  | x :: xs => by
    have := length_encodeList xs
    simp only [encodeList] at this
    simp [encodeList, encodeListOnto, Erlang.erlang.«length/1», this, bind, Except.bind]

theorem from_list_refines (xs : List Lynx.Term) :
    Erlang.skew_list.«from_list/1» (encodeList xs) = .ok (encode (SkewList.fromList xs)) := by
  simp only [Erlang.skew_list.«from_list/1», bind, Except.bind, length_encodeList]
  exact build_encode xs

/-! ### nth -/

theorem nth_tree_encode : ∀ (t : Tree Lynx.Term) (w i : Nat) (y : Lynx.Term), t.Shaped w → i < w →
    Tree.nthTree w i t = some y →
    Erlang.skew_list.«nth_tree/3» (.integer w) (.integer i) (encodeTree t) = .ok y
  | .leaf x, w, i, y, h, hi, hy => by
    rw [Tree.shaped_leaf] at h; subst h
    have : i = 0 := by omega
    subst this
    simp [Tree.nthTree] at hy; subst hy
    simp [Erlang.skew_list.«nth_tree/3», encodeTree]
  | .node x l r, w, 0, y, h, _, hy => by
    rw [Tree.shaped_node] at h
    simp [Tree.nthTree] at hy; subst hy
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«nth_tree/3».eq_def]
    simp [encodeTree, hw]
  | .node x l r, w, j + 1, y, h, hi, hy => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have hdiv := natCast_div2 w
    rw [Erlang.skew_list.«nth_tree/3».eq_def]
    simp only [encodeTree]
    · rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), hdiv]
      simp only [Tree.nthTree] at hy
      by_cases hc : j < w / 2
      · rw [ite_eq_left hc] at hy
        have := nth_tree_encode l (w / 2) j y hl hc hy
        have c1 : ((j + 1 : Nat) : Int) ≤ ((w / 2 : Nat) : Int) := by omega
        simp only [bind, Except.bind, Erlang.erlang.«=</2_integers», ite_eq_left c1, Erlang.erlang.«-/2_integers»]
        rw [show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega]
        exact this
      · rw [ite_eq_right hc] at hy
        have := nth_tree_encode r (w / 2) (j - w / 2) y hr (by omega) hy
        have c1 : ¬ ((j + 1 : Nat) : Int) ≤ ((w / 2 : Nat) : Int) := by omega
        simp only [bind, Except.bind, Erlang.erlang.«=</2_integers», ite_eq_right c1, Erlang.erlang.«-/2_integers»]
        rw [show ((j + 1 : Nat) : Int) - 1 - ((w / 2 : Nat) : Int) = ((j - w / 2 : Nat) : Int) by omega]
        exact this

theorem nth_trees_encode : ∀ (ts : List (Nat × Tree Lynx.Term)) (i : Nat) (y : Lynx.Term),
    (∀ p ∈ ts, p.2.Shaped p.1) → SkewList.nthTrees i ts = some y →
    Erlang.skew_list.«nth_trees/2» (.integer i) (encodeSpine ts) = .ok y
  | [], _, _, _, hy => by simp [SkewList.nthTrees] at hy
  | (w, t) :: rest, i, y, hs, hy => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    simp only [SkewList.nthTrees] at hy
    by_cases hc : i < w
    · rw [ite_eq_left hc] at hy
      have := nth_tree_encode t w i y ht hc hy
      simp [Erlang.skew_list.«nth_trees/2», encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith,
        show (i : Int) < w by omega, this]
    · rw [ite_eq_right hc] at hy
      have ih := nth_trees_encode rest (i - w) y (fun p hp => hs p (by simp [hp])) hy
      have e : (i : Int) - w = ((i - w : Nat) : Int) := by omega
      simp [Erlang.skew_list.«nth_trees/2», encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith,
        show ¬ (i : Int) < w by omega, bind, Except.bind, e, ih]

theorem nth_refines (n : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«nth/2» n (encode m) = match n with
      | .integer k => (m.nth k).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases n with
  | integer k =>
    by_cases hr : 1 ≤ k ∧ k ≤ m.len
    · have hlen := SkewList.length_correct hv
      have hi : (k - 1).toNat < (m.trees.flatMap (fun p => p.2.toList)).length := by
        simp only [SkewList.toList] at hlen; omega
      obtain ⟨y, hy⟩ : ∃ y, SkewList.nthTrees (k - 1).toNat m.trees = some y := by
        rw [SkewList.nthTrees_eq _ _ hv.1, List.getElem?_eq_getElem hi]; exact ⟨_, rfl⟩
      have := nth_trees_encode m.trees (k - 1).toNat y hv.1 hy
      have e : k - 1 = (((k - 1).toNat : Nat) : Int) := by omega
      have hy' : SkewList.nthTrees (k.toNat - 1) m.trees = some y := by
        rw [show k.toNat - 1 = (k - 1).toNat by omega]; exact hy
      simp [Erlang.skew_list.«nth/2», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
        hr.1, hr.2, bind, Except.bind, SkewList.nth, hy', Except.mapError]
      rw [e]; exact this
    · by_cases h1 : 1 ≤ k
      · have h2 : ¬ k ≤ m.len := fun h => hr ⟨h1, h⟩
        simp [Erlang.skew_list.«nth/2», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
          h1, h2, SkewList.nth, Except.mapError, encodeError]
      · by_cases h2 : k ≤ m.len <;>
        simp [Erlang.skew_list.«nth/2», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
          h1, h2, SkewList.nth, Except.mapError, encodeError]
  | _ => simp [Erlang.skew_list.«nth/2», encode]

/-! ### update -/

theorem update_tree_encode : ∀ (t : Tree Lynx.Term) (w i : Nat) (x : Lynx.Term), t.Shaped w → i < w →
    Erlang.skew_list.«update_tree/4» (.integer w) (.integer i) x (encodeTree t) =
      .ok (encodeTree (Tree.updateTree w i x t))
  | .leaf y, w, i, x, h, hi => by
    rw [Tree.shaped_leaf] at h; subst h
    have : i = 0 := by omega
    subst this
    simp [Erlang.skew_list.«update_tree/4», encodeTree, Tree.updateTree]
  | .node y l r, w, 0, x, h, _ => by
    rw [Tree.shaped_node] at h
    have hw : (w : Int) ≠ 1 := by omega
    rw [Erlang.skew_list.«update_tree/4».eq_def]
    simp [encodeTree, hw, Tree.updateTree]
  | .node y l r, w, j + 1, x, h, hi => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have hdiv := natCast_div2 w
    rw [Erlang.skew_list.«update_tree/4».eq_def]
    simp only [encodeTree]
    rw [Erlang.erlang.«div/2_nonneg» _ _ (by omega) (by decide), hdiv]
    by_cases hc : j < w / 2
    · have := update_tree_encode l (w / 2) j x hl hc
      have c1 : ((j + 1 : Nat) : Int) ≤ ((w / 2 : Nat) : Int) := by omega
      simp only [bind, Except.bind, Erlang.erlang.«=</2_integers», ite_eq_left c1, Erlang.erlang.«-/2_integers»]
      rw [show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, this]
      simp [Tree.updateTree, hc, encodeTree]
    · have := update_tree_encode r (w / 2) (j - w / 2) x hr (by omega)
      have c1 : ¬ ((j + 1 : Nat) : Int) ≤ ((w / 2 : Nat) : Int) := by omega
      simp only [bind, Except.bind, Erlang.erlang.«=</2_integers», ite_eq_right c1, Erlang.erlang.«-/2_integers»]
      rw [show ((j + 1 : Nat) : Int) - 1 - ((w / 2 : Nat) : Int) = ((j - w / 2 : Nat) : Int) by omega, this]
      simp [Tree.updateTree, hc, encodeTree]

theorem update_trees_encode : ∀ (ts : List (Nat × Tree Lynx.Term)) (i : Nat) (x : Lynx.Term),
    (∀ p ∈ ts, p.2.Shaped p.1) → i < (ts.map Prod.fst).sum →
    Erlang.skew_list.«update_trees/3» (.integer i) x (encodeSpine ts) =
      .ok (encodeSpine (SkewList.updateTrees i x ts))
  | [], _, _, _, hi => by simp at hi
  | (w, t) :: rest, i, x, hs, hi => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    by_cases hc : i < w
    · have := update_tree_encode t w i x ht hc
      simp [Erlang.skew_list.«update_trees/3», encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith,
        show (i : Int) < w by omega, this, bind, Except.bind, SkewList.updateTrees, hc]
    · simp at hi
      have ih := update_trees_encode rest (i - w) x (fun p hp => hs p (by simp [hp])) (by omega)
      have e : (i : Int) - w = ((i - w : Nat) : Int) := by omega
      simp [Erlang.skew_list.«update_trees/3», encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith,
        show ¬ (i : Int) < w by omega, bind, Except.bind, e, ih, SkewList.updateTrees, hc]

theorem update_refines (n x : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«update/3» n x (encode m) = match n with
      | .integer k => ((m.update k x).map encode).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases n with
  | integer k =>
    by_cases hr : 1 ≤ k ∧ k ≤ m.len
    · have hsum : (k - 1).toNat < (m.trees.map Prod.fst).sum := by have := hv.2.2; omega
      have := update_trees_encode m.trees (k - 1).toNat x hv.1 hsum
      have e : k - 1 = (((k - 1).toNat : Nat) : Int) := by omega
      have hu : m.update k x = .ok ⟨m.len, SkewList.updateTrees (k - 1).toNat x m.trees⟩ := by
        simp [SkewList.update, hr.1, hr.2]
      show Erlang.skew_list.«update/3» (.integer k) x (encode m) = ((m.update k x).map encode).mapError encodeError
      rw [hu]
      simp [Erlang.skew_list.«update/3», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
        hr.1, hr.2, bind, Except.bind, Except.map, Except.mapError]
      rw [e, this]
      simp [encode]
    · by_cases h1 : 1 ≤ k
      · have h2 : ¬ k ≤ m.len := fun h => hr ⟨h1, h⟩
        simp [Erlang.skew_list.«update/3», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
          h1, h2, SkewList.update, Except.map, Except.mapError, encodeError]
      · by_cases h2 : k ≤ m.len <;>
        simp [Erlang.skew_list.«update/3», encode, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«and/2»,
          h1, h2, SkewList.update, Except.map, Except.mapError, encodeError]
  | _ => simp [Erlang.skew_list.«update/3», encode]

/-! ### nthtail -/

theorem drop_tree_encode : ∀ (t : Tree Lynx.Term) (w k : Nat) (rest : List (Nat × Tree Lynx.Term)),
    t.Shaped w → k < w →
    Erlang.skew_list.«drop_tree/4» (.integer w) (.integer k) (encodeTree t) (encodeSpine rest) =
      .ok (encodeSpine (SkewList.dropTree w k t rest))
  | t, w, 0, rest, _, _ => by
    simp [Erlang.skew_list.«drop_tree/4», SkewList.dropTree, encodeSpine]
  | .leaf _, w, _ + 1, rest, h, hk => by rw [Tree.shaped_leaf] at h; omega
  | .node x l r, w, j + 1, rest, h, hk => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have hdiv := natCast_div2 w
    rw [Erlang.skew_list.«drop_tree/4».eq_def]
    simp only [encodeTree]
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [hdiv] at hd
    have hm : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
    simp only [Lynx.Except.guard, Lynx.Except.tryWith, bind, Except.bind, hd, Erlang.erlang.«>/2_integers»,
      Erlang.erlang.«-/2_integers», hm, SkewList.dropTree, pure, Except.pure]
    by_cases hc : w / 2 ≤ j
    · rw [ite_eq_left (show ((w / 2 : Nat) : Int) < ((j + 1 : Nat) : Int) by omega), ite_eq_left hc]
      simp only [Lynx.Term.true]
      rw [show (j : Int) - ((w / 2 : Nat) : Int) = ((j - w / 2 : Nat) : Int) by omega]
      exact drop_tree_encode r (w / 2) (j - w / 2) rest hr (by omega)
    · rw [ite_eq_right (show ¬ ((w / 2 : Nat) : Int) < ((j + 1 : Nat) : Int) by omega), ite_eq_right hc]
      simp only [Lynx.Term.false]
      have := drop_tree_encode l (w / 2) j ((w / 2, r) :: rest) hl (by omega)
      simp only [encodeSpine] at this
      simpa [hm] using this

theorem drop_trees_encode : ∀ (k : Nat) (ts : List (Nat × Tree Lynx.Term)),
    (∀ p ∈ ts, p.2.Shaped p.1) → k ≤ (ts.map Prod.fst).sum →
    Erlang.skew_list.«drop_trees/2» (.integer k) (encodeSpine ts) = .ok (encodeSpine (SkewList.dropTrees k ts))
  | 0, ts, _, _ => by cases ts <;> simp [Erlang.skew_list.«drop_trees/2», SkewList.dropTrees]
  | k + 1, [], _, hk => by simp at hk
  | k + 1, (w, t) :: rest, hs, hk => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    simp only [SkewList.dropTrees]
    by_cases hc : w ≤ k + 1
    · rw [ite_eq_left hc]
      simp at hk
      have ih := drop_trees_encode (k + 1 - w) rest (fun p hp => hs p (by simp [hp])) (by omega)
      have e : ((k + 1 : Nat) : Int) - w = ((k + 1 - w : Nat) : Int) := by omega
      rw [Erlang.skew_list.«drop_trees/2».eq_def]
      simp only [encodeSpine, Erlang.erlang.«>=/2_integers», Erlang.erlang.«-/2_integers»]
      rw [ite_eq_left (show (w : Int) ≤ ((k + 1 : Nat) : Int) by omega)]
      simp only [Lynx.Except.guard_ok, Lynx.Term.true, bind, Except.bind, e, ih]
    · rw [ite_eq_right hc]
      have := drop_tree_encode t w (k + 1) rest ht (by omega)
      rw [Erlang.skew_list.«drop_trees/2».eq_def]
      simp only [encodeSpine, Erlang.erlang.«>=/2_integers»]
      rw [ite_eq_right (show ¬ (w : Int) ≤ ((k + 1 : Nat) : Int) by omega)]
      simp only [Lynx.Except.guard_ok, Lynx.Term.false]
      exact this

theorem nthtail_refines (n : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«nthtail/2» n (encode m) = match n with
      | .integer k => ((m.nthtail k).map encode).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases n with
  | integer k =>
    show _ = ((m.nthtail k).map encode).mapError encodeError
    by_cases hz : k = 0
    · subst hz; simp [Erlang.skew_list.«nthtail/2», encode, SkewList.nthtail, Except.map, Except.mapError]
    · by_cases hr : 1 ≤ k ∧ k ≤ m.len
      · have hd := drop_trees_encode k.toNat m.trees hv.1 (by have := hv.2.2; omega)
        have e : k = ((k.toNat : Nat) : Int) := by omega
        have hnt : m.nthtail k = .ok ⟨m.len - k.toNat, SkewList.dropTrees k.toNat m.trees⟩ := by
          simp [SkewList.nthtail, hz, hr.1, hr.2]
        rw [hnt]
        simp [Erlang.skew_list.«nthtail/2», encode, Lynx.Except.guard, Lynx.Except.tryWith,
          Erlang.erlang.«and/2», hz, hr.1, hr.2, bind, Except.bind, Except.map, Except.mapError]
        rw [e, hd]
        simp only [encode]
        simp
        have hm : max k 0 = k := Int.max_eq_left (by omega)
        rw [hm]
        exact ⟨by omega, rfl⟩
      · have hnt : m.nthtail k = .error .functionClause := by
          simp only [SkewList.nthtail]; rw [ite_eq_right hz, ite_eq_right hr]
        rw [hnt]
        by_cases h1 : 1 ≤ k <;> by_cases h2 : k ≤ m.len
        · exact absurd ⟨h1, h2⟩ hr
        all_goals simp [Erlang.skew_list.«nthtail/2», encode, Lynx.Except.guard, Lynx.Except.tryWith,
            Erlang.erlang.«and/2», Except.map, Except.mapError, encodeError, hz, h1, h2]
  | _ => simp [Erlang.skew_list.«nthtail/2», encode]

/-! ### reverse -/

theorem reverse_refines (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«reverse/1» (encode m) = .ok (encode (SkewList.fromList m.toList.reverse)) := by
  have hm : encode m = Lynx.Term.tuple ⟨[.atom "skew_list", .integer m.len, encodeSpine m.trees]⟩ := rfl
  have hl := to_list_refines m hv.1
  have hb := build_rev_encode m.toList
  rw [← SkewList.length_correct hv] at hb
  rw [hm] at hl ⊢
  simp only [Erlang.skew_list.«reverse/1», bind, Except.bind]
  rw [← hm] at hl ⊢
  simp only [hl, hb]

/-! ### append -/

theorem to_list_onto_encode :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : List Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«to_list_onto/2» (encodeSpine ts) (encodeList acc) =
        .ok (encodeList (ts.flatMap (fun p => p.2.toList) ++ acc))
  | [], _, _ => rfl
  | (w, t) :: rest, acc, hs => by
    have ih := to_list_onto_encode rest acc (fun p hp => hs p (by simp [hp]))
    have ht := to_list_tree_encode t w (encodeList (rest.flatMap (fun p => p.2.toList) ++ acc)) (hs (w, t) (by simp))
    rw [Erlang.skew_list.«to_list_onto/2».eq_def]
    simp only [encodeSpine]
    rw [ih]
    simp only [bind, Except.bind]
    rw [ht]
    simp only [List.flatMap_cons, List.append_assoc, encodeList, encodeListOnto_append]

theorem append_refines (m1 m2 : SkewList Lynx.Term) (hv1 : m1.Valid) (hv2 : m2.Valid) :
    Erlang.skew_list.«append/2» (encode m1) (encode m2) = .ok (encode (m1.toList.foldr SkewList.cons m2)) := by
  have hl := to_list_refines m1 hv1.1
  have hl2 := to_list_refines m2 hv2.1
  have hn1 := SkewList.length_correct hv1
  have hn2 := SkewList.length_correct hv2
  have h1 : encode m1 = Lynx.Term.tuple ⟨[.atom "skew_list", .integer m1.len, encodeSpine m1.trees]⟩ := rfl
  have h2 : encode m2 = Lynx.Term.tuple ⟨[.atom "skew_list", .integer m2.len, encodeSpine m2.trees]⟩ := rfl
  have hsp := SkewList.append_spec m1 hv2
  rw [h1] at hl
  rw [h1, h2]
  simp only [Erlang.skew_list.«append/2», Lynx.Except.guard, Lynx.Except.tryWith, bind, Except.bind,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«=</2_integers»]
  rw [← h1] at hl ⊢
  rw [← h2]
  by_cases hc : (m2.len : Int) ≤ (m1.len : Int)
  · have ho := to_list_onto_encode m1.trees m2.toList hv1.1
    have hb := build_encode (m1.toList ++ m2.toList)
    rw [List.length_append, ← hn1, ← hn2] at hb
    have heq : SkewList.fromList (m1.toList ++ m2.toList) = m1.toList.foldr SkewList.cons m2 :=
      (SkewList.eq_iff_toList_eq (SkewList.fromList_valid _) hsp.1).2 (by rw [SkewList.fromList_correct, hsp.2])
    simp only [hc, ite_true, Lynx.Term.true, pure, Except.pure, hl2, ho]
    rw [show ((m1.len : Int) + (m2.len : Int)) = ((m1.len + m2.len : Nat) : Int) by omega]
    rw [← heq, ← hb]
    rfl
  · have hrev := reverse_onto_encode m1.toList .nil
    rw [show encodeListOnto m1.toList.reverse .nil = encodeList m1.toList.reverse from rfl] at hrev
    have hfr := from_list_rev_encode m1.toList.reverse m2
    have heq : List.foldl (fun s x => SkewList.cons x s) m2 m1.toList.reverse = m1.toList.foldr SkewList.cons m2 :=
      SkewList.consAll_eq_foldr _ _
    simp only [hc, ite_false, Lynx.Term.false, pure, Except.pure, hl, hrev, hfr, heq]
    rfl

end SkewProofs
