namespace SkewProofs

open SkewModel

/-! Oracle link lemmas: the translated OTP oracle on `encodeList xs` equals the
Layer 1 `List` oracle, errors mapped through `encodeError`. -/

theorem hd_link (xs : List Lynx.Term) :
    Erlang.erlang.«hd/1» (encodeList xs) = (List.hdE xs).mapError encodeError := by
  cases xs <;> rfl

theorem tl_link (xs : List Lynx.Term) :
    Erlang.erlang.«tl/1» (encodeList xs) = ((List.tlE xs).map encodeList).mapError encodeError := by
  cases xs <;> rfl

theorem encodeList_cons (x : Lynx.Term) (xs : List Lynx.Term) :
    encodeList (x :: xs) = .cons x (encodeList xs) := rfl

/-- A term `erlang:length/1` accepts is a proper list. -/
theorem length_sound : ∀ (l v : Lynx.Term), Erlang.erlang.«length/1» l = .ok v →
    ∃ xs, l = encodeList xs := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[], rfl⟩
  | cons x xs _ ih =>
    intro v h
    simp only [Erlang.erlang.«length/1»] at h
    cases hl : Erlang.erlang.«length/1» xs with
    | error e => rw [hl] at h; simp [bind, Except.bind] at h
    | ok n =>
      obtain ⟨ys, rfl⟩ := ih n hl
      exact ⟨x :: ys, rfl⟩
  | _ => intro v h; simp [Erlang.erlang.«length/1»] at h

/-- `erlang:length/1` only ever raises `badarg`. -/
theorem length_error : ∀ (l : Lynx.Term) (e : Lynx.Exception), Erlang.erlang.«length/1» l = .error e →
    e = .error (.atom "badarg") := by
  intro l
  induction l with
  | cons x xs _ ih =>
    intro e h
    simp only [Erlang.erlang.«length/1»] at h
    cases hl : Erlang.erlang.«length/1» xs with
    | error e' => rw [hl] at h; simp [bind, Except.bind] at h; subst h; exact ih e' hl
    | ok n =>
      rw [hl] at h
      cases n <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | _ => intro e h; simp_all [Erlang.erlang.«length/1», throw, throwThe, MonadExceptOf.throw]

theorem nth_1_link : ∀ (xs : List Lynx.Term) (k : Int), 1 ≤ k →
    Erlang.lists.«nth_1/2» (.integer k) (encodeList xs) = (List.nthE k xs).mapError encodeError
  | [], k, _ => by
    simp [Erlang.lists.«nth_1/2», encodeList, encodeListOnto, List.nthE_nil, Except.mapError, encodeError]
  | x :: xs, k, hk => by
    by_cases h1 : k = 1
    · subst h1; simp [Erlang.lists.«nth_1/2», encodeList, encodeListOnto, List.nthE_one, Except.mapError]
    · have ih := nth_1_link xs (k - 1) (by omega)
      simp only [encodeList] at ih
      rw [Erlang.lists.«nth_1/2».eq_def]
      simp [encodeList, encodeListOnto, h1, bind, Except.bind, ih, List.nthE_succ k x xs (by omega)]

theorem nth_link (n : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«nth/2» n (encodeList xs) = match n with
      | .integer k => (List.nthE k xs).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases xs with
  | nil =>
    cases n <;> simp [Erlang.lists.«nth/2», encodeList, encodeListOnto, List.nthE_nil, Except.mapError,
      encodeError, Lynx.Except.guard, Lynx.Except.tryWith]
  | cons x xs =>
    cases n with
    | integer k =>
      by_cases h1 : k = 1
      · subst h1; simp [Erlang.lists.«nth/2», encodeList, encodeListOnto, List.nthE_one, Except.mapError]
      · by_cases h2 : k > 1
        · have := nth_1_link (x :: xs) k (by omega)
          simp only [encodeList, encodeListOnto] at this
          simp [Erlang.lists.«nth/2», encodeList, encodeListOnto, h1, h2, Lynx.Except.guard,
            Lynx.Except.tryWith, Erlang.erlang.«and/2»]
          exact this
        · simp [Erlang.lists.«nth/2», encodeList, encodeListOnto, h1, h2, Lynx.Except.guard,
            Lynx.Except.tryWith, Erlang.erlang.«and/2», List.nthE_lt_one k _ (by omega), Except.mapError,
            encodeError]
    | _ => simp [Erlang.lists.«nth/2», encodeList, encodeListOnto]

theorem rep_link : ∀ (xs : List Lynx.Term) (k : Int) (x : Lynx.Term), 1 ≤ k → k ≤ xs.length →
    Erlang.skew_list_laws.«rep/3» (.integer k) x (encodeList xs) = .ok (encodeList (xs.set (k - 1).toNat x))
  | [], k, _, h1, h2 => by simp at h2; omega
  | y :: ys, k, x, h1, h2 => by
    by_cases hk : k = 1
    · subst hk; simp [Erlang.skew_list_laws.«rep/3», encodeList, encodeListOnto]
    · have ih := rep_link ys (k - 1) x (by omega) (by simp at h2; omega)
      simp only [encodeList] at ih
      have e : (k - 1).toNat = (k - 1 - 1).toNat + 1 := by omega
      rw [Erlang.skew_list_laws.«rep/3».eq_def, e, List.set_cons_succ]
      simp only [encodeList, encodeListOnto] at ih ⊢
      simp [hk, bind, Except.bind, ih]

theorem ref_update_link (n x : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.skew_list_laws.«ref_update/3» n x (encodeList xs) = match n with
      | .integer k => ((List.updateE k x xs).map encodeList).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases n with
  | integer k =>
    simp only [Erlang.skew_list_laws.«ref_update/3», nth_link, List.updateE]
    have hs := List.nthE_spec k xs
    cases hn : List.nthE k xs with
    | error e => simp [Except.mapError, bind, Except.bind, Except.map]
    | ok v =>
      rw [hn] at hs
      have hr : 1 ≤ k ∧ k ≤ xs.length := by
        by_cases h1 : 1 ≤ k
        · simp only [h1, ite_true] at hs
          split at hs
          · rename_i y hy
            have := (List.getElem?_eq_some_iff.mp hy).1
            exact ⟨h1, by omega⟩
          · cases hs
        · simp [h1] at hs
      simp [Except.mapError, bind, Except.bind, Except.map, rep_link xs k x hr.1 hr.2]
  | _ => simp [Erlang.skew_list_laws.«ref_update/3», nth_link, bind, Except.bind]

theorem nthtail_1_link : ∀ (xs : List Lynx.Term) (k : Int), 1 ≤ k →
    Erlang.lists.«nthtail_1/2» (.integer k) (encodeList xs) =
      ((List.nthtailE k xs).map encodeList).mapError encodeError
  | [], k, hk => by
    simp [Erlang.lists.«nthtail_1/2», encodeList, encodeListOnto, List.nthtailE_nil, show k ≠ 0 by omega,
      Except.map, Except.mapError, encodeError]
  | x :: xs, k, hk => by
    by_cases h1 : k = 1
    · subst h1
      simp [Erlang.lists.«nthtail_1/2», encodeList, encodeListOnto, List.nthtailE_one, Except.map,
        Except.mapError]
    · have ih := nthtail_1_link xs (k - 1) (by omega)
      rw [List.nthtailE_succ k x xs hk, ← ih]
      rw [Erlang.lists.«nthtail_1/2».eq_def]
      simp [encodeList, encodeListOnto, h1, bind, Except.bind]

theorem nthtail_link (n : Lynx.Term) (xs : List Lynx.Term) :
    Erlang.lists.«nthtail/2» n (encodeList xs) = match n with
      | .integer k => ((List.nthtailE k xs).map encodeList).mapError encodeError
      | _ => .error (.error (.atom "function_clause")) := by
  cases n with
  | integer k =>
    show _ = ((List.nthtailE k xs).map encodeList).mapError encodeError
    by_cases h0 : k = 0
    · subst h0
      cases xs <;> simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto, List.nthtailE_zero,
        Except.map, Except.mapError]
    · cases xs with
      | nil =>
        simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto, List.nthtailE_nil, h0, Except.map,
          Except.mapError, encodeError]
      | cons x xs =>
        by_cases h1 : k = 1
        · subst h1
          simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto, List.nthtailE_one, Except.map,
            Except.mapError]
        · by_cases h2 : k > 1
          · have := nthtail_1_link (x :: xs) k (by omega)
            simp only [encodeList, encodeListOnto] at this
            simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto, h0, h1, h2, Lynx.Except.guard,
              Lynx.Except.tryWith, Erlang.erlang.«and/2»]
            exact this
          · simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto, h0, h1, h2, Lynx.Except.guard,
              Lynx.Except.tryWith, Erlang.erlang.«and/2», List.nthtailE_neg k _ (by omega), Except.map,
              Except.mapError, encodeError]
  | _ => simp [Erlang.lists.«nthtail/2», encodeList, encodeListOnto]

/-! ### reverse -/

theorem lists_reverse2_encode : ∀ (xs : List Lynx.Term) (acc : Lynx.Term),
    Erlang.lists.«reverse/2» (encodeList xs) acc = .ok (encodeListOnto xs.reverse acc)
  | [], acc => rfl
  | x :: xs, acc => by
    have := lists_reverse2_encode xs (.cons x acc)
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, Erlang.lists.«reverse/2», this, List.reverse_cons,
      encodeListOnto_append]

theorem reverse_link (xs : List Lynx.Term) :
    Erlang.lists.«reverse/1» (encodeList xs) = .ok (encodeList xs.reverse) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · have := lists_reverse2_encode (c :: rest) (Lynx.Term.list [b, a])
    simp only [Erlang.lists.«reverse/1», encodeList, encodeListOnto] at this ⊢
    rw [this]
    simp [encodeListOnto_append, encodeListOnto]

/-! ### append -/

theorem plusplus_encode : ∀ (xs : List Lynx.Term) (r : Lynx.Term),
    Erlang.erlang.«++/2» (encodeList xs) r = .ok (encodeListOnto xs r)
  | [], r => rfl
  | x :: xs, r => by
    have := plusplus_encode xs r
    simp only [encodeList] at this
    simp only [encodeList, encodeListOnto, Erlang.erlang.«++/2», this, bind, Except.bind]

theorem append_link (xs ys : List Lynx.Term) :
    Erlang.lists.«append/2» (encodeList xs) (encodeList ys) = .ok (encodeList (xs ++ ys)) := by
  simp only [Erlang.lists.«append/2», plusplus_encode xs (encodeList ys)]
  simp only [encodeList, encodeListOnto_append]

end SkewProofs
