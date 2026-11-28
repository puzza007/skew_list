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

end SkewProofs
