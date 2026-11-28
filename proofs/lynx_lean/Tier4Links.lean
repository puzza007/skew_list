namespace SkewProofs

open SkewModel

/-! Tier 4 refinements and oracle links. -/

/-- An Erlang pair `{X, Y}`. -/
abbrev pairT (x y : Lynx.Term) : Lynx.Term := .tuple #[x, y]

/-! ### zip -/

theorem zip_tree_big (w : Int) (hw : w ≠ 1) (x l1 r1 y l2 r2 : Lynx.Term) :
    Erlang.skew_list.«zip_tree/3» (.integer w) (.tuple #[x, l1, r1]) (.tuple #[y, l2, r2]) =
      (do
        let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let a ← Erlang.skew_list.«zip_tree/3» h l1 l2
        let h' ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
        let b ← Erlang.skew_list.«zip_tree/3» h' r1 r2
        pure (.tuple #[.tuple #[x, y], a, b])) := by
  rw [Erlang.skew_list.«zip_tree/3».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hw
  · rename_i h1 h2 _; cases h1; cases h2; rfl
  · rename_i _ hall; exact (hall _ _ _ _ _ _ rfl rfl).elim

theorem zip_tree_encode : ∀ (w : Nat) (a b : Tree Lynx.Term), a.Shaped w → b.Shaped w →
    Erlang.skew_list.«zip_tree/3» (.integer w) (encodeTree a) (encodeTree b) =
      .ok (encodeTree (Tree.zipWith pairT a b))
  | w, .leaf x, .leaf y, ha, _ => by
    rw [Tree.shaped_leaf] at ha; subst ha
    rw [Erlang.skew_list.«zip_tree/3».eq_def]
    simp [encodeTree, Tree.zipWith]
  | w, .node x l r, .node y l' r', ha, hb => by
    rw [Tree.shaped_node] at ha hb
    obtain ⟨h3, _, hl, hr⟩ := ha
    obtain ⟨_, _, hl', hr'⟩ := hb
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    simp only [encodeTree]
    rw [zip_tree_big w (by omega)]
    simp only [bind, Except.bind, hd, zip_tree_encode (w / 2) l l' hl hl', zip_tree_encode (w / 2) r r' hr hr']
    rfl
  | w, .leaf _, .node _ _ _, ha, hb => by
    rw [Tree.shaped_leaf] at ha; rw [Tree.shaped_node] at hb; omega
  | w, .node _ _ _, .leaf _, ha, hb => by
    rw [Tree.shaped_node] at ha; rw [Tree.shaped_leaf] at hb; omega

theorem zip_spine_encode : ∀ (as bs : List (Nat × Tree Lynx.Term)), as.map Prod.fst = bs.map Prod.fst →
    (∀ p ∈ as, p.2.Shaped p.1) → (∀ p ∈ bs, p.2.Shaped p.1) →
    Erlang.skew_list.«zip_spine/2» (encodeSpine as) (encodeSpine bs) =
      .ok (encodeSpine (SkewList.zipSpine pairT as bs))
  | [], [], _, _, _ => by rw [Erlang.skew_list.«zip_spine/2».eq_def]; rfl
  | (w, a) :: as, (w', b) :: bs, hsz, ha, hb => by
    simp only [List.map_cons, List.cons.injEq] at hsz
    obtain ⟨rfl, hsz⟩ := hsz
    rw [Erlang.skew_list.«zip_spine/2».eq_def]
    simp only [encodeSpine, Lynx.Except.guard, Lynx.Except.tryWith, Erlang.erlang.«=:=/2_integers», ite_true,
      Lynx.Term.true, bind, Except.bind,
      zip_tree_encode w a b (ha (w, a) (by simp)) (hb (w, b) (by simp)),
      zip_spine_encode as bs hsz (fun p hp => ha p (by simp [hp])) (fun p hp => hb p (by simp [hp]))]
    rfl
  | [], _ :: _, hsz, _, _ => by simp at hsz
  | _ :: _, [], hsz, _, _ => by simp at hsz

theorem zip_refines (m1 m2 : SkewList Lynx.Term) (h1 : m1.Valid) (h2 : m2.Valid) :
    Erlang.skew_list.«zip/2» (encode m1) (encode m2) =
      if m1.len = m2.len then .ok (encode (SkewList.zipWith pairT m1 m2)) else .error fcError := by
  simp only [Erlang.skew_list.«zip/2», encode, Lynx.Except.guard, Lynx.Except.tryWith,
    Erlang.erlang.«=:=/2_integers»]
  by_cases hl : m1.len = m2.len
  · have hsz := SkewList.same_sizes h1 h2 hl
    simp only [show (m2.len : Int) = m1.len by omega, ite_true, Lynx.Term.true, bind, Except.bind,
      zip_spine_encode m1.trees m2.trees hsz h1.1 h2.1, hl]
    rfl
  · simp [show ¬ ((m2.len : Int) = m1.len) by omega, hl, Lynx.Term.false]

theorem zip3_link : ∀ (xs ys : List Lynx.Term),
    Erlang.lists.«zip/3» (encodeList xs) (encodeList ys) (.atom "fail") =
      if xs.length = ys.length then .ok (encodeList (List.zipWith pairT xs ys)) else .error fcError
  | [], [] => by rw [Erlang.lists.«zip/3».eq_def]; rfl
  | [], _ :: _ => by rw [Erlang.lists.«zip/3».eq_def]; simp [encodeList, encodeListOnto]
  | _ :: _, [] => by rw [Erlang.lists.«zip/3».eq_def]; simp [encodeList, encodeListOnto]
  | x :: xs, y :: ys => by
    have ih := zip3_link xs ys
    simp only [encodeList] at ih
    rw [Erlang.lists.«zip/3».eq_def]
    simp only [encodeList, encodeListOnto, bind, Except.bind, ih, List.length_cons, List.zipWith_cons_cons]
    by_cases h : xs.length = ys.length
    · simp [h]
    · simp [h]

theorem zip_agrees (m1 m2 : SkewList Lynx.Term) (h1 : m1.Valid) (h2 : m2.Valid) :
    (m1.len = m2.len ∧ (SkewList.zipWith pairT m1 m2).Valid ∧
        Erlang.skew_list.«zip/2» (encode m1) (encode m2) = .ok (encode (SkewList.zipWith pairT m1 m2)) ∧
        Erlang.lists.«zip/2» (encodeList m1.toList) (encodeList m2.toList) =
          .ok (encodeList (SkewList.zipWith pairT m1 m2).toList)) ∨
      (Erlang.skew_list.«zip/2» (encode m1) (encode m2) = .error fcError ∧
        Erlang.lists.«zip/2» (encodeList m1.toList) (encodeList m2.toList) = .error fcError) := by
  have l1 := SkewList.length_correct h1
  have l2 := SkewList.length_correct h2
  rw [zip_refines m1 m2 h1 h2, Erlang.lists.«zip/2», zip3_link]
  by_cases hl : m1.len = m2.len
  · have hz := SkewList.zipWith_spec pairT h1 h2 hl
    left
    refine ⟨hl, hz.1, by simp [hl], ?_⟩
    rw [ite_eq_left (by omega), hz.2]
  · right
    exact ⟨by simp [hl], by rw [ite_eq_right (by omega)]⟩

/-! ### unzip -/

/-- An Erlang 2-tuple's elements. -/
def untuple2 : Lynx.Term → Option (Lynx.Term × Lynx.Term)
  | .tuple ⟨[a, b]⟩ => some (a, b)
  | _ => none

theorem untuple2_some {v a b : Lynx.Term} (h : untuple2 v = some (a, b)) : v = .tuple #[a, b] := by
  unfold untuple2 at h
  split at h
  · cases h; rfl
  · cases h

/-- Unzips a tree of pairs, as `skew_list:unzip_tree/2`; `none` when some
element is not a 2-tuple. -/
def unzipT : Tree Lynx.Term → Option (Tree Lynx.Term × Tree Lynx.Term)
  | .leaf v => (untuple2 v).map fun p => (.leaf p.1, .leaf p.2)
  | .node v l r => do
    let p ← untuple2 v
    let (l1, l2) ← unzipT l
    let (r1, r2) ← unzipT r
    pure (.node p.1 l1 r1, .node p.2 l2 r2)

theorem unzip_pair_eq (v : Lynx.Term) :
    Erlang.skew_list.«unzip_pair/1» v =
      match untuple2 v with
      | some (a, b) => .ok (.tuple #[a, b])
      | none => .error fcError := by
  cases hu : untuple2 v with
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [untuple2_some hu]; rfl
  | none =>
    unfold Erlang.skew_list.«unzip_pair/1»
    split
    · simp [untuple2] at hu
    · rfl

theorem unzip_tree_node (w : Int) (hw : w ≠ 1) (v l r : Lynx.Term) :
    Erlang.skew_list.«unzip_tree/2» (.integer w) (.tuple #[v, l, r]) =
      (do
        let p ← Erlang.skew_list.«unzip_pair/1» v
        match p with
        | .tuple ⟨[a, b]⟩ => do
          let h ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
          let q ← Erlang.skew_list.«unzip_tree/2» h l
          match q with
          | .tuple ⟨[l1, l2]⟩ => do
            let h' ← Erlang.erlang.«div/2» (.integer w) (.integer 2)
            let q' ← Erlang.skew_list.«unzip_tree/2» h' r
            match q' with
            | .tuple ⟨[r1, r2]⟩ => pure (.tuple #[.tuple #[a, l1, r1], .tuple #[b, l2, r2]])
            | z => .error (.error (.tuple #[.atom "badmatch", z]))
          | z => .error (.error (.tuple #[.atom "badmatch", z]))
        | z => .error (.error (.tuple #[.atom "badmatch", z]))) := by
  rw [Erlang.skew_list.«unzip_tree/2».eq_def]
  split
  · next heq => injection heq with h; exact absurd h hw
  · rename_i htup _; cases htup; rfl
  · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem unzipT_spec : ∀ (w : Nat) (t : Tree Lynx.Term), t.Shaped w →
    match unzipT t with
    | some (a, b) => a.Shaped w ∧ b.Shaped w ∧ ∃ ps, t.toList.mapM untuple2 = some ps ∧
        a.toList = ps.map Prod.fst ∧ b.toList = ps.map Prod.snd
    | none => t.toList.mapM untuple2 = none
  | w, .leaf v, h => by
    rw [Tree.shaped_leaf] at h; subst h
    simp only [unzipT, Tree.toList]
    cases hu : untuple2 v with
    | none => simp [hu]
    | some p =>
      obtain ⟨a, b⟩ := p
      simp [hu, Tree.Shaped, Tree.toList]
  | w, .node v l r, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have il := unzipT_spec (w / 2) l hl
    have ir := unzipT_spec (w / 2) r hr
    simp only [unzipT, Tree.toList, List.mapM_cons, List.mapM_append]
    cases hu : untuple2 v with
    | none => simp [hu]
    | some p =>
      obtain ⟨x, y⟩ := p
      cases hlz : unzipT l with
      | none => rw [hlz] at il; simp [hu, hlz, il]
      | some lp =>
        obtain ⟨l1, l2⟩ := lp
        rw [hlz] at il
        obtain ⟨sl1, sl2, pl, hpl, el1, el2⟩ := il
        cases hrz : unzipT r with
        | none => rw [hrz] at ir; simp [hu, hlz, hrz, hpl, ir]
        | some rp =>
          obtain ⟨r1, r2⟩ := rp
          rw [hrz] at ir
          obtain ⟨sr1, sr2, pr, hpr, er1, er2⟩ := ir
          simp only [hu, hlz, hrz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hpl, hpr]
          refine ⟨by rw [Tree.shaped_node]; exact ⟨h3, hodd, sl1, sr1⟩,
            by rw [Tree.shaped_node]; exact ⟨h3, hodd, sl2, sr2⟩, (x, y) :: (pl ++ pr), rfl, ?_, ?_⟩
          · simp [Tree.toList, el1, er1]
          · simp [Tree.toList, el2, er2]

theorem unzip_tree_encode : ∀ (w : Nat) (t : Tree Lynx.Term), t.Shaped w →
    Erlang.skew_list.«unzip_tree/2» (.integer w) (encodeTree t) =
      match unzipT t with
      | some (a, b) => .ok (.tuple #[encodeTree a, encodeTree b])
      | none => .error fcError
  | w, .leaf v, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«unzip_tree/2».eq_def]
    simp only [encodeTree, unzipT]
    simp [unzip_pair_eq]
    cases untuple2 v <;> rfl
  | w, .node v l r, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    simp only [encodeTree]
    rw [unzip_tree_node w (by omega), unzip_pair_eq]
    simp only [unzipT]
    cases untuple2 v with
    | none => rfl
    | some p =>
      obtain ⟨x, y⟩ := p
      simp only [bind, Except.bind, hd, unzip_tree_encode (w / 2) l hl]
      cases unzipT l with
      | none => rfl
      | some lp =>
        obtain ⟨l1, l2⟩ := lp
        simp only [unzip_tree_encode (w / 2) r hr]
        cases unzipT r with
        | none => rfl
        | some rp => rfl

/-- Unzips a spine tree by tree, as `skew_list:unzip_spine/1`. -/
def unzipS : List (Nat × Tree Lynx.Term) → Option (List (Nat × Tree Lynx.Term) × List (Nat × Tree Lynx.Term))
  | [] => some ([], [])
  | (w, t) :: rest => do
    let (a, b) ← unzipT t
    let (as, bs) ← unzipS rest
    pure ((w, a) :: as, (w, b) :: bs)

theorem unzip_spine_encode : ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
    Erlang.skew_list.«unzip_spine/1» (encodeSpine ts) =
      match unzipS ts with
      | some (as, bs) => .ok (.tuple #[encodeSpine as, encodeSpine bs])
      | none => .error fcError
  | [], _ => rfl
  | (w, t) :: rest, hs => by
    rw [Erlang.skew_list.«unzip_spine/1».eq_def]
    simp only [encodeSpine, unzipS, bind, Except.bind, unzip_tree_encode w t (hs (w, t) (by simp))]
    cases unzipT t with
    | none => rfl
    | some p =>
      obtain ⟨a, b⟩ := p
      simp only [unzip_spine_encode rest (fun q hq => hs q (by simp [hq]))]
      cases unzipS rest with
      | none => rfl
      | some q => rfl

theorem unzipS_spec : ∀ (ts : List (Nat × Tree Lynx.Term)), (∀ p ∈ ts, p.2.Shaped p.1) →
    match unzipS ts with
    | some (as, bs) => as.map Prod.fst = ts.map Prod.fst ∧ bs.map Prod.fst = ts.map Prod.fst ∧
        (∀ p ∈ as, p.2.Shaped p.1) ∧ (∀ p ∈ bs, p.2.Shaped p.1) ∧
        ∃ ps, (ts.flatMap (fun p => p.2.toList)).mapM untuple2 = some ps ∧
          as.flatMap (fun p => p.2.toList) = ps.map Prod.fst ∧ bs.flatMap (fun p => p.2.toList) = ps.map Prod.snd
    | none => (ts.flatMap (fun p => p.2.toList)).mapM untuple2 = none
  | [], _ => by simp [unzipS]
  | (w, t) :: rest, hs => by
    have it := unzipT_spec w t (hs (w, t) (by simp))
    have ir := unzipS_spec rest (fun q hq => hs q (by simp [hq]))
    simp only [unzipS, List.flatMap_cons, List.mapM_append]
    cases ht : unzipT t with
    | none => rw [ht] at it; simp [it]
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [ht] at it
      obtain ⟨sa, sb, pt, hpt, ea, eb⟩ := it
      cases hr : unzipS rest with
      | none => rw [hr] at ir; simp [hpt, ir]
      | some q =>
        obtain ⟨as, bs⟩ := q
        rw [hr] at ir
        obtain ⟨fa, fb, sas, sbs, pr, hpr, eas, ebs⟩ := ir
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, hpt, hpr]
        refine ⟨by simp [fa], by simp [fb], ?_, ?_, pt ++ pr, rfl, by simp [ea, eas], by simp [eb, ebs]⟩
        · intro p hp; simp only [List.mem_cons] at hp; rcases hp with rfl | hp
          · exact sa
          · exact sas p hp
        · intro p hp; simp only [List.mem_cons] at hp; rcases hp with rfl | hp
          · exact sb
          · exact sbs p hp

theorem unzip3_link : ∀ (ts xs ys : List Lynx.Term),
    Erlang.lists.«unzip/3» (encodeList ts) (encodeList xs) (encodeList ys) =
      match ts.mapM untuple2 with
      | some ps => .ok (.tuple #[encodeList (xs.reverse ++ ps.map Prod.fst), encodeList (ys.reverse ++ ps.map Prod.snd)])
      | none => .error fcError
  | [], xs, ys => by
    have r1 := reverse_link xs
    have r2 := reverse_link ys
    simp only [encodeList] at r1 r2
    rw [Erlang.lists.«unzip/3».eq_def]
    simp [encodeList, encodeListOnto, bind, Except.bind, r1, r2]
  | t :: ts, xs, ys => by
    rw [Erlang.lists.«unzip/3».eq_def]
    simp only [List.mapM_cons]
    cases hu : untuple2 t with
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [untuple2_some hu]
      have ih := unzip3_link ts (x :: xs) (y :: ys)
      simp only [encodeList] at ih ⊢
      simp only [encodeListOnto] at ih ⊢
      rw [ih]
      cases ts.mapM untuple2 with
      | none => rfl
      | some ps => simp
    | none =>
      simp only [encodeList, encodeListOnto]
      split
      · rename_i heq; injection heq with h1 _; subst h1; simp [untuple2] at hu
      · rename_i heq; cases heq
      · simp [hu]

theorem unzip_agrees (m : SkewList Lynx.Term) (hv : m.Valid) :
    (∃ as bs ps, (⟨m.len, as⟩ : SkewList Lynx.Term).Valid ∧ (⟨m.len, bs⟩ : SkewList Lynx.Term).Valid ∧
        m.toList.mapM untuple2 = some ps ∧
        (⟨m.len, as⟩ : SkewList Lynx.Term).toList = ps.map Prod.fst ∧
        (⟨m.len, bs⟩ : SkewList Lynx.Term).toList = ps.map Prod.snd ∧
        Erlang.skew_list.«unzip/1» (encode m) = .ok (.tuple #[encode ⟨m.len, as⟩, encode ⟨m.len, bs⟩]) ∧
        Erlang.lists.«unzip/1» (encodeList m.toList) =
          .ok (.tuple #[encodeList (ps.map Prod.fst), encodeList (ps.map Prod.snd)])) ∨
      (m.toList.mapM untuple2 = none ∧ Erlang.skew_list.«unzip/1» (encode m) = .error fcError ∧
        Erlang.lists.«unzip/1» (encodeList m.toList) = .error fcError) := by
  have hs := unzipS_spec m.trees hv.1
  have hl : Erlang.lists.«unzip/1» (encodeList m.toList) =
      Erlang.lists.«unzip/3» (encodeList m.toList) (encodeList []) (encodeList []) := rfl
  rw [hl, unzip3_link]
  simp only [Erlang.skew_list.«unzip/1», encode, bind, Except.bind, unzip_spine_encode m.trees hv.1]
  obtain ⟨_, hok, hlen⟩ := hv
  cases hz : unzipS m.trees with
  | none =>
    rw [hz] at hs
    right
    simp only [SkewList.toList] at hs ⊢
    refine ⟨hs, ?_, ?_⟩ <;> simp [hs]
  | some q =>
    obtain ⟨as, bs⟩ := q
    rw [hz] at hs
    obtain ⟨fa, fb, sas, sbs, ps, hps, eas, ebs⟩ := hs
    left
    refine ⟨as, bs, ps, ⟨sas, by rw [fa]; exact hok, by rw [fa]; exact hlen⟩,
      ⟨sbs, by rw [fb]; exact hok, by rw [fb]; exact hlen⟩, hps, eas, ebs, rfl, ?_⟩
    simp only [SkewList.toList] at hps ⊢
    simp [hps]

theorem all_pairs_sound : ∀ (xs : List Lynx.Term),
    Erlang.skew_list_laws.«all_pairs/1» (encodeList xs) = .ok (.atom "true") → (xs.mapM untuple2).isSome
  | [], _ => rfl
  | x :: xs, h => by
    rw [Erlang.skew_list_laws.«all_pairs/1».eq_def] at h
    simp only [encodeList, encodeListOnto] at h
    cases hu : untuple2 x with
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [untuple2_some hu] at h
      have ih := all_pairs_sound xs (by simpa [encodeList] using h)
      simp only [List.mapM_cons, hu]
      cases hm : xs.mapM untuple2 with
      | none => rw [hm] at ih; cases ih
      | some ps => rfl
    | none =>
      exfalso
      split at h
      · rename_i heq; cases heq
      · rename_i heq; injection heq with h1 _; subst h1; simp [untuple2] at hu
      · simp at h
      · cases h

/-! ### mapfoldl and mapfoldr -/

/-- One call `{Y, Acc1} = F(X, Acc)`: `{badmatch, V}` when `F` returns a
non-pair `V`. -/
def pf (d : Lynx.Dispatcher) (f x a : Lynx.Term) : Except Lynx.Exception (Lynx.Term × Lynx.Term) := do
  let v ← Lynx.Dispatcher.pure d f #[x, a]
  match untuple2 v with
  | some p => .ok p
  | none => .error (.error (.tuple #[.atom "badmatch", v]))

/-- The pair a successful accumulating step returns. -/
abbrev pairOf {γ : Type} (enc : γ → Lynx.Term) (p : γ × Lynx.Term) : Lynx.Term := .tuple #[enc p.1, p.2]

theorem mapfoldl_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (w : Nat) (t : Tree Lynx.Term) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list.«mapfoldl_tree/4» d f acc (.integer w) (encodeTree t) =
        pairOf encodeTree <$> t.mapAccLM (pf d f) acc
  | w, .leaf x, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«mapfoldl_tree/4».eq_def]
    simp only [encodeTree, Tree.mapAccLM, pf]
    simp only [show ((1 : Nat) : Int) = 1 from rfl]
    cases Lynx.Dispatcher.pure d f #[x, acc] with
    | error e => rfl
    | ok v =>
      cases hu : untuple2 v with
      | some p => obtain ⟨y, a⟩ := p; rw [untuple2_some hu]; rfl
      | none =>
        simp only [bind, Except.bind, hu]
        split
        · simp [untuple2] at hu
        · rfl
  | w, .node x l r, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    rw [Erlang.skew_list.«mapfoldl_tree/4».eq_def]
    simp only [encodeTree]
    split
    · next heq => injection heq with h1; omega
    · rename_i htup _
      cases htup
      simp only [Tree.mapAccLM, pf, bind, Except.bind]
      cases Lynx.Dispatcher.pure d f #[x, acc] with
      | error e => rfl
      | ok v =>
        cases hu : untuple2 v with
        | none =>
          simp only [hu]
          split
          · simp [untuple2] at hu
          · rfl
        | some p =>
          obtain ⟨y, a⟩ := p
          rw [untuple2_some hu]
          simp only [untuple2, hd, mapfoldl_tree_encode d f (w / 2) l a hl]
          cases l.mapAccLM (pf d f) a with
          | error e => rfl
          | ok q =>
            simp only [Functor.map, Except.map, mapfoldl_tree_encode d f (w / 2) r q.2 hr]
            cases r.mapAccLM (pf d f) q.2 with
            | error e => rfl
            | ok u => rfl
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem mapfoldl_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«mapfoldl_spine/3» d f acc (encodeSpine ts) =
        pairOf encodeSpine <$> SkewList.spineAccLM (pf d f) acc ts
  | [], acc, _ => rfl
  | (w, t) :: rest, acc, hs => by
    rw [Erlang.skew_list.«mapfoldl_spine/3».eq_def]
    simp only [encodeSpine, SkewList.spineAccLM, bind, Except.bind,
      mapfoldl_tree_encode d f w t acc (hs (w, t) (by simp))]
    cases t.mapAccLM (pf d f) acc with
    | error e => rfl
    | ok q =>
      simp only [Functor.map, Except.map, mapfoldl_spine_encode d f rest q.2 (fun p hp => hs p (by simp [hp]))]
      cases SkewList.spineAccLM (pf d f) q.2 rest with
      | error e => rfl
      | ok u => rfl

theorem mapfoldl_refines (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«mapfoldl/3» d f acc (encode m) =
      if isFun f 2 then pairOf encode <$> m.mapAccLM (pf d f) acc else .error fcError := by
  simp only [Erlang.skew_list.«mapfoldl/3», encode, is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp only [hf, ite_true, Lynx.Term.true, bind, Except.bind, mapfoldl_spine_encode d f m.trees acc hv.1,
      SkewList.mapAccLM]
    cases SkewList.spineAccLM (pf d f) acc m.trees <;> rfl
  · simp [hf, Lynx.Term.false]

theorem mapfoldl_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
      Erlang.lists.«mapfoldl_1/3» d f acc (encodeList xs) = pairOf encodeList <$> List.mapAccLM (pf d f) acc xs
  | [], acc => by rw [Erlang.lists.«mapfoldl_1/3».eq_def]; rfl
  | x :: xs, acc => by
    rw [Erlang.lists.«mapfoldl_1/3».eq_def]
    simp only [encodeList, encodeListOnto, List.mapAccLM, pf, bind, Except.bind]
    cases Lynx.Dispatcher.pure d f #[x, acc] with
    | error e => rfl
    | ok v =>
      cases hu : untuple2 v with
      | none =>
        simp only [hu]
        split
        · simp [untuple2] at hu
        · rfl
      | some p =>
        obtain ⟨y, a⟩ := p
        rw [untuple2_some hu]
        have ih := mapfoldl_1_link d f xs a
        simp only [encodeList] at ih
        simp only [untuple2, ih]
        cases List.mapAccLM (pf d f) a xs with
        | error e => rfl
        | ok q => rfl

theorem mapfoldl_link (d : Lynx.Dispatcher) (f acc : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«mapfoldl/3» d f acc (encodeList xs) =
      if isFun f 2 then pairOf encodeList <$> List.mapAccLM (pf d f) acc xs else .error fcError := by
  simp only [Erlang.lists.«mapfoldl/3», is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, mapfoldl_1_link d f xs acc]
  · simp [hf, Lynx.Term.false]

/-- Both return the same elements and accumulator (the skew result valid), or
both raise the same exception. -/
theorem mapfoldl_agrees (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    (∃ m' a', m'.Valid ∧ Erlang.skew_list.«mapfoldl/3» d f acc (encode m) = .ok (.tuple #[encode m', a']) ∧
        Erlang.lists.«mapfoldl/3» d f acc (encodeList m.toList) = .ok (.tuple #[encodeList m'.toList, a'])) ∨
      (∃ e, Erlang.skew_list.«mapfoldl/3» d f acc (encode m) = .error e ∧
        Erlang.lists.«mapfoldl/3» d f acc (encodeList m.toList) = .error e) := by
  rw [mapfoldl_refines d f acc m hv, mapfoldl_link]
  by_cases hf : isFun f 2
  · simp only [hf, ite_true]
    rw [← SkewList.mapAccLM_order]
    cases hm : m.mapAccLM (pf d f) acc with
    | ok q => exact Or.inl ⟨q.1, q.2, SkewList.mapAccLM_valid _ hv hm, rfl, rfl⟩
    | error e => exact Or.inr ⟨e, rfl, rfl⟩
  · simp only [hf]
    exact Or.inr ⟨_, rfl, rfl⟩

theorem mapfoldr_tree_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (w : Nat) (t : Tree Lynx.Term) (acc : Lynx.Term), t.Shaped w →
      Erlang.skew_list.«mapfoldr_tree/4» d f acc (.integer w) (encodeTree t) =
        pairOf encodeTree <$> t.mapAccRM (pf d f) acc
  | w, .leaf x, acc, h => by
    rw [Tree.shaped_leaf] at h; subst h
    rw [Erlang.skew_list.«mapfoldr_tree/4».eq_def]
    simp only [encodeTree, Tree.mapAccRM, pf]
    simp only [show ((1 : Nat) : Int) = 1 from rfl]
    cases Lynx.Dispatcher.pure d f #[x, acc] with
    | error e => rfl
    | ok v =>
      cases hu : untuple2 v with
      | some p => obtain ⟨y, a⟩ := p; rw [untuple2_some hu]; rfl
      | none =>
        simp only [bind, Except.bind, hu]
        split
        · simp [untuple2] at hu
        · rfl
  | w, .node x l r, acc, h => by
    have h' := h
    rw [Tree.shaped_node] at h'
    obtain ⟨h3, _, hl, hr⟩ := h'
    have hd := Erlang.erlang.«div/2_nonneg» (w : Int) 2 (by omega) (by decide)
    rw [natCast_div2] at hd
    rw [Erlang.skew_list.«mapfoldr_tree/4».eq_def]
    simp only [encodeTree]
    split
    · next heq => injection heq with h1; omega
    · rename_i htup _
      cases htup
      simp only [Tree.mapAccRM, pf, bind, Except.bind, hd, mapfoldr_tree_encode d f (w / 2) r acc hr]
      cases r.mapAccRM (pf d f) acc with
      | error e => rfl
      | ok u =>
        simp only [Functor.map, Except.map, mapfoldr_tree_encode d f (w / 2) l u.2 hl]
        cases l.mapAccRM (pf d f) u.2 with
        | error e => rfl
        | ok q =>
          simp only []
          cases Lynx.Dispatcher.pure d f #[x, q.2] with
          | error e => rfl
          | ok v =>
            cases hu : untuple2 v with
            | none =>
              simp only [hu]
              split
              · simp [untuple2] at hu
              · rfl
            | some p => obtain ⟨y, a⟩ := p; rw [untuple2_some hu]; rfl
    · rename_i _ hall; exact (hall _ _ _ rfl).elim

theorem mapfoldr_spine_encode (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (ts : List (Nat × Tree Lynx.Term)) (acc : Lynx.Term), (∀ p ∈ ts, p.2.Shaped p.1) →
      Erlang.skew_list.«mapfoldr_spine/3» d f acc (encodeSpine ts) =
        pairOf encodeSpine <$> SkewList.spineAccRM (pf d f) acc ts
  | [], acc, _ => rfl
  | (w, t) :: rest, acc, hs => by
    rw [Erlang.skew_list.«mapfoldr_spine/3».eq_def]
    simp only [encodeSpine, SkewList.spineAccRM, bind, Except.bind,
      mapfoldr_spine_encode d f rest acc (fun p hp => hs p (by simp [hp]))]
    cases SkewList.spineAccRM (pf d f) acc rest with
    | error e => rfl
    | ok u =>
      simp only [Functor.map, Except.map, mapfoldr_tree_encode d f w t u.2 (hs (w, t) (by simp))]
      cases t.mapAccRM (pf d f) u.2 with
      | error e => rfl
      | ok q => rfl

theorem mapfoldr_refines (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    Erlang.skew_list.«mapfoldr/3» d f acc (encode m) =
      if isFun f 2 then pairOf encode <$> m.mapAccRM (pf d f) acc else .error fcError := by
  simp only [Erlang.skew_list.«mapfoldr/3», encode, is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp only [hf, ite_true, Lynx.Term.true, bind, Except.bind, mapfoldr_spine_encode d f m.trees acc hv.1,
      SkewList.mapAccRM]
    cases SkewList.spineAccRM (pf d f) acc m.trees <;> rfl
  · simp [hf, Lynx.Term.false]

theorem mapfoldr_1_link (d : Lynx.Dispatcher) (f : Lynx.Term) :
    ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
      Erlang.lists.«mapfoldr_1/3» d f acc (encodeList xs) = pairOf encodeList <$> List.mapAccRM (pf d f) acc xs
  | [], acc => by rw [Erlang.lists.«mapfoldr_1/3».eq_def]; rfl
  | x :: xs, acc => by
    have ih := mapfoldr_1_link d f xs acc
    simp only [encodeList] at ih
    rw [Erlang.lists.«mapfoldr_1/3».eq_def]
    simp only [encodeList, encodeListOnto, List.mapAccRM, pf, bind, Except.bind, ih]
    cases List.mapAccRM (pf d f) acc xs with
    | error e => rfl
    | ok q =>
      simp only [Functor.map, Except.map]
      cases Lynx.Dispatcher.pure d f #[x, q.2] with
      | error e => rfl
      | ok v =>
        cases hu : untuple2 v with
        | none =>
          simp only [hu]
          split
          · simp [untuple2] at hu
          · rfl
        | some p => obtain ⟨y, a⟩ := p; rw [untuple2_some hu]; rfl

theorem mapfoldr_link (d : Lynx.Dispatcher) (f acc : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«mapfoldr/3» d f acc (encodeList xs) =
      if isFun f 2 then pairOf encodeList <$> List.mapAccRM (pf d f) acc xs else .error fcError := by
  simp only [Erlang.lists.«mapfoldr/3», is_function_2, Lynx.Except.guard, Lynx.Except.tryWith]
  by_cases hf : isFun f 2
  · simp [hf, Lynx.Term.true, mapfoldr_1_link d f xs acc]
  · simp [hf, Lynx.Term.false]

theorem mapfoldr_agrees (d : Lynx.Dispatcher) (f acc : Lynx.Term) (m : SkewList Lynx.Term) (hv : m.Valid) :
    (∃ m' a', m'.Valid ∧ Erlang.skew_list.«mapfoldr/3» d f acc (encode m) = .ok (.tuple #[encode m', a']) ∧
        Erlang.lists.«mapfoldr/3» d f acc (encodeList m.toList) = .ok (.tuple #[encodeList m'.toList, a'])) ∨
      (∃ e, Erlang.skew_list.«mapfoldr/3» d f acc (encode m) = .error e ∧
        Erlang.lists.«mapfoldr/3» d f acc (encodeList m.toList) = .error e) := by
  rw [mapfoldr_refines d f acc m hv, mapfoldr_link]
  by_cases hf : isFun f 2
  · simp only [hf, ite_true]
    rw [← SkewList.mapAccRM_order]
    cases hm : m.mapAccRM (pf d f) acc with
    | ok q => exact Or.inl ⟨q.1, q.2, SkewList.mapAccRM_valid _ hv hm, rfl, rfl⟩
    | error e => exact Or.inr ⟨e, rfl, rfl⟩
  · simp only [hf]
    exact Or.inr ⟨_, rfl, rfl⟩

end SkewProofs
