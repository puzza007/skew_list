-module(skew_list_laws).
-moduledoc """
Lynx laws for `skew_list`. Never shipped.

Every `-law`/`-proof` pair comes before the first function. Law names differ
from predicate names (`<law>_ensures`, `<law>_requires`) because Lynx looks
laws and functions up by the same name and arity.
""".

-export([
    new_matches_list_ensures/0,
    new_preserves_valid_ensures/0,
    cons_matches_list_requires/2,
    cons_matches_list_ensures/2,
    cons_preserves_valid_requires/2,
    cons_preserves_valid_ensures/2,
    hd_matches_erlang_requires/1,
    hd_matches_erlang_ensures/1,
    hd_raises_like_erlang_requires/1,
    hd_raises_like_erlang_ensures/1,
    tl_matches_erlang_requires/1,
    tl_matches_erlang_ensures/1,
    tl_raises_like_erlang_requires/1,
    tl_raises_like_erlang_ensures/1,
    tl_preserves_valid_requires/1,
    tl_preserves_valid_ensures/1,
    length_matches_erlang_requires/1,
    length_matches_erlang_ensures/1,
    to_list_matches_list_requires/1,
    to_list_matches_list_ensures/1,
    from_list_matches_list_requires/1,
    from_list_matches_list_ensures/1,
    from_list_raises_like_erlang_ensures/1,
    from_list_preserves_valid_requires/1,
    from_list_preserves_valid_ensures/1,
    equal_iff_elements_equal_requires/2,
    equal_iff_elements_equal_ensures/2,
    obs_hd_cons_requires/2,
    obs_hd_cons_ensures/2,
    obs_tl_cons_requires/2,
    obs_tl_cons_ensures/2,
    obs_length_cons_requires/2,
    obs_length_cons_ensures/2,
    nth_matches_lists_requires/2,
    nth_matches_lists_ensures/2,
    nth_raises_like_lists_requires/2,
    nth_raises_like_lists_ensures/2,
    update_matches_ref_update_requires/3,
    update_matches_ref_update_ensures/3,
    update_raises_like_ref_update_requires/3,
    update_raises_like_ref_update_ensures/3,
    update_preserves_valid_requires/3,
    update_preserves_valid_ensures/3,
    nthtail_matches_lists_requires/2,
    nthtail_matches_lists_ensures/2,
    nthtail_raises_like_lists_requires/2,
    nthtail_raises_like_lists_ensures/2,
    nthtail_preserves_valid_requires/2,
    nthtail_preserves_valid_ensures/2,
    valid_in_range0/2,
    obs_nth_1_is_hd_requires/1,
    obs_nth_1_is_hd_ensures/1,
    foldl_matches_lists_requires/3,
    foldl_matches_lists_ensures/3,
    foldl_raises_like_lists_requires/3,
    foldl_raises_like_lists_ensures/3,
    foldr_matches_lists_requires/3,
    foldr_matches_lists_ensures/3,
    foldr_raises_like_lists_requires/3,
    foldr_raises_like_lists_ensures/3,
    foldr_returns/3,
    foldr_finishes/3,
    map_matches_lists_requires/2,
    map_matches_lists_ensures/2,
    map_raises_like_lists_requires/2,
    map_raises_like_lists_ensures/2,
    map_preserves_valid_requires/2,
    map_preserves_valid_ensures/2,
    map_returns/2,
    map_finishes/2,
    filter_matches_lists_requires/2,
    filter_matches_lists_ensures/2,
    filter_raises_like_lists_requires/2,
    filter_raises_like_lists_ensures/2,
    filter_preserves_valid_requires/2,
    filter_preserves_valid_ensures/2,
    filter_returns/2,
    filter_finishes/2,
    last_matches_lists_requires/1,
    last_matches_lists_ensures/1,
    last_raises_like_lists_requires/1,
    last_raises_like_lists_ensures/1,
    member_matches_lists_requires/2,
    member_matches_lists_ensures/2,
    all_matches_lists_requires/2,
    all_matches_lists_ensures/2,
    all_raises_like_lists_requires/2,
    all_raises_like_lists_ensures/2,
    all_returns/2,
    all_finishes/2,
    any_matches_lists_requires/2,
    any_matches_lists_ensures/2,
    any_raises_like_lists_requires/2,
    any_raises_like_lists_ensures/2,
    any_returns/2,
    any_finishes/2,
    sublist_matches_lists_requires/2,
    sublist_matches_lists_ensures/2,
    sublist_raises_like_lists_requires/2,
    sublist_raises_like_lists_ensures/2,
    sublist_preserves_valid_requires/2,
    sublist_preserves_valid_ensures/2,
    sublist_matches_lists_at_requires/3,
    sublist_matches_lists_at_ensures/3,
    sublist_raises_like_lists_at_requires/3,
    sublist_raises_like_lists_at_ensures/3,
    sublist_preserves_valid_at_requires/3,
    sublist_preserves_valid_at_ensures/3,
    split_matches_lists_requires/2,
    split_matches_lists_ensures/2,
    split_raises_like_lists_requires/2,
    split_raises_like_lists_ensures/2,
    split_preserves_valid_requires/2,
    split_preserves_valid_ensures/2,
    duplicate_matches_lists_requires/2,
    duplicate_matches_lists_ensures/2,
    duplicate_raises_like_lists_requires/2,
    duplicate_raises_like_lists_ensures/2,
    duplicate_preserves_valid_requires/2,
    duplicate_preserves_valid_ensures/2,
    zip_matches_lists_requires/2,
    zip_matches_lists_ensures/2,
    zip_raises_like_lists_requires/2,
    zip_raises_like_lists_ensures/2,
    zip_preserves_valid_requires/2,
    zip_preserves_valid_ensures/2,
    unzip_matches_lists_requires/1,
    unzip_matches_lists_ensures/1,
    unzip_raises_like_lists_requires/1,
    unzip_raises_like_lists_ensures/1,
    unzip_preserves_valid_requires/1,
    unzip_preserves_valid_ensures/1,
    all_pairs/1,
    mapfoldl_matches_lists_requires/3,
    mapfoldl_matches_lists_ensures/3,
    mapfoldl_raises_like_lists_requires/3,
    mapfoldl_raises_like_lists_ensures/3,
    mapfoldl_preserves_valid_requires/3,
    mapfoldl_preserves_valid_ensures/3,
    mapfoldl_returns/3,
    mapfoldl_finishes/3,
    mapfoldr_matches_lists_requires/3,
    mapfoldr_matches_lists_ensures/3,
    mapfoldr_raises_like_lists_requires/3,
    mapfoldr_raises_like_lists_ensures/3,
    mapfoldr_preserves_valid_requires/3,
    mapfoldr_preserves_valid_ensures/3,
    mapfoldr_returns/3,
    mapfoldr_finishes/3,
    obs_samples_reachable_ensures/0,
    foldl_returns/3,
    foldl_finishes/3,
    samples/0,
    sample_id/1,
    sample_raise/1,
    sample_throw/1,
    sample_maybe/1,
    sample_add/2,
    sample_raise2/2,
    sample_throw2/2,
    sample_exit2/2,
    sample_pair2/2,
    append_matches_lists_requires/2,
    append_matches_lists_ensures/2,
    append_preserves_valid_requires/2,
    append_preserves_valid_ensures/2,
    reverse_matches_lists_requires/1,
    reverse_matches_lists_ensures/1,
    reverse_preserves_valid_requires/1,
    reverse_preserves_valid_ensures/1,
    is_valid/1,
    valid_in_range/2,
    ref_update/3,
    is_proper/1,
    elements/1
]).

-law(#{name => {new_matches_list, []}, ensures => new_matches_list_ensures}).
-proof(
    ~"""
simp [«new_matches_list_ensures/0», Erlang.skew_list.«new/0», «elements/1», «elements_spine/2»]
"""
).

-law(#{name => {new_preserves_valid, []}, ensures => new_preserves_valid_ensures}).
-proof(
    ~"""
simp [«new_preserves_valid_ensures/0», Erlang.skew_list.«new/0», «is_valid/1», «spine_ok/1»,
  «sum_sizes/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«and/2»,
  Lynx.Except.guard, Lynx.Except.tryWith]
"""
).

-law(#{
    name => {cons_matches_list, [x, s]},
    requires => cons_matches_list_requires,
    ensures => cons_matches_list_ensures
}).
-proof(
    ~"""
simp only [«cons_matches_list_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
have hv' := SkewModel.SkewList.cons_valid x hv
simp only [«cons_matches_list_ensures/2», SkewProofs.cons_refines, bind, Except.bind,
  SkewProofs.elements_encode _ hv'.1, SkewProofs.elements_encode _ hv.1,
  SkewModel.SkewList.cons_correct]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {cons_preserves_valid, [x, s]},
    requires => cons_preserves_valid_requires,
    ensures => cons_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«cons_preserves_valid_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«cons_preserves_valid_ensures/2», SkewProofs.cons_refines, bind, Except.bind]
exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.cons_valid x hv)
"""
).

-law(#{
    name => {hd_matches_erlang, [s]},
    requires => hd_matches_erlang_requires,
    ensures => hd_matches_erlang_ensures
}).
-proof(
    ~"""
simp only [«hd_matches_erlang_requires/1», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hvalid, hpos⟩ := requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ hvalid
simp [SkewProofs.length_refines, bind, Except.bind] at hpos
have hlen := SkewModel.SkewList.length_correct hv
obtain ⟨y, ys, hys⟩ : ∃ y ys, m.toList = y :: ys := by
  cases h : m.toList with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons y ys => exact ⟨y, ys, rfl⟩
simp only [«hd_matches_erlang_ensures/1», SkewProofs.hd_refines _ hv.1, SkewModel.SkewList.hd_correct,
  hys, SkewModel.List.hdE, Except.mapError, bind, Except.bind, SkewProofs.elements_encode _ hv.1,
  SkewProofs.hd_link]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {hd_raises_like_erlang, [s]},
    requires => hd_raises_like_erlang_requires,
    ensures => hd_raises_like_erlang_ensures
}).
-proof(
    ~"""
simp only [«hd_raises_like_erlang_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«hd_raises_like_erlang_ensures/1», SkewProofs.hd_refines _ hv.1, SkewModel.SkewList.hd_correct,
  SkewProofs.elements_encode _ hv.1, SkewProofs.hd_link, bind, Except.bind]
cases m.toList <;> simp [SkewModel.List.hdE, Except.mapError, Lynx.Except.tryWith, SkewProofs.encodeError]
"""
).

-law(#{
    name => {tl_matches_erlang, [s]},
    requires => tl_matches_erlang_requires,
    ensures => tl_matches_erlang_ensures
}).
-proof(
    ~"""
simp only [«tl_matches_erlang_requires/1», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hvalid, hpos⟩ := requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ hvalid
simp [SkewProofs.length_refines, bind, Except.bind] at hpos
have hlen := SkewModel.SkewList.length_correct hv
obtain ⟨y, ys, hys⟩ : ∃ y ys, m.toList = y :: ys := by
  cases h : m.toList with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons y ys => exact ⟨y, ys, rfl⟩
have htl := SkewModel.SkewList.tl_correct m
rw [hys] at htl
obtain ⟨s', hmt, hs'⟩ : ∃ s', m.tl = .ok s' ∧ s'.toList = ys := by
  cases h : m.tl with
  | error e => rw [h] at htl; simp [Except.map, SkewModel.List.tlE] at htl
  | ok s' => rw [h] at htl; simp [Except.map, SkewModel.List.tlE] at htl; exact ⟨s', rfl, htl⟩
have hv' := SkewModel.SkewList.tl_valid hv hmt
simp only [«tl_matches_erlang_ensures/1», SkewProofs.tl_refines _ hv, hmt, Except.map, Except.mapError,
  bind, Except.bind, SkewProofs.elements_encode _ hv'.1, SkewProofs.elements_encode _ hv.1, hs', hys,
  SkewProofs.tl_link, SkewModel.List.tlE]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {tl_raises_like_erlang, [s]},
    requires => tl_raises_like_erlang_requires,
    ensures => tl_raises_like_erlang_ensures
}).
-proof(
    ~"""
simp only [«tl_raises_like_erlang_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
have htl := SkewModel.SkewList.tl_correct m
simp only [«tl_raises_like_erlang_ensures/1», SkewProofs.tl_refines _ hv, SkewProofs.elements_encode _ hv.1,
  SkewProofs.tl_link, bind, Except.bind]
cases hmt : m.tl with
| error e =>
  rw [hmt] at htl
  cases hl : m.toList with
  | nil =>
    rw [hl] at htl; simp [Except.map, SkewModel.List.tlE] at htl; subst htl
    simp [Except.map, Except.mapError, Lynx.Except.tryWith, SkewModel.List.tlE, SkewProofs.encodeError]
  | cons y ys => rw [hl] at htl; simp [Except.map, SkewModel.List.tlE] at htl
| ok s' =>
  have hv' := SkewModel.SkewList.tl_valid hv hmt
  rw [hmt] at htl
  cases hl : m.toList with
  | nil => rw [hl] at htl; simp [Except.map, SkewModel.List.tlE] at htl
  | cons y ys =>
    rw [hl] at htl; simp [Except.map, SkewModel.List.tlE] at htl
    simp [Except.map, Except.mapError, Lynx.Except.tryWith, SkewModel.List.tlE,
      SkewProofs.elements_encode _ hv'.1, htl, bind, Except.bind]
"""
).

-law(#{
    name => {tl_preserves_valid, [s]},
    requires => tl_preserves_valid_requires,
    ensures => tl_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«tl_preserves_valid_requires/1», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hvalid, hpos⟩ := requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ hvalid
simp [SkewProofs.length_refines, bind, Except.bind] at hpos
have hlen := SkewModel.SkewList.length_correct hv
obtain ⟨y, ys, hys⟩ : ∃ y ys, m.toList = y :: ys := by
  cases h : m.toList with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons y ys => exact ⟨y, ys, rfl⟩
have htl := SkewModel.SkewList.tl_correct m
rw [hys] at htl
obtain ⟨s', hmt, hs'⟩ : ∃ s', m.tl = .ok s' ∧ s'.toList = ys := by
  cases h : m.tl with
  | error e => rw [h] at htl; simp [Except.map, SkewModel.List.tlE] at htl
  | ok s' => rw [h] at htl; simp [Except.map, SkewModel.List.tlE] at htl; exact ⟨s', rfl, htl⟩
have hv' := SkewModel.SkewList.tl_valid hv hmt
simp only [«tl_preserves_valid_ensures/1», SkewProofs.tl_refines _ hv, hmt, Except.map, Except.mapError,
  bind, Except.bind]
exact SkewProofs.is_valid_encode _ hv'
"""
).

-law(#{
    name => {length_matches_erlang, [s]},
    requires => length_matches_erlang_requires,
    ensures => length_matches_erlang_ensures
}).
-proof(
    ~"""
simp only [«length_matches_erlang_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«length_matches_erlang_ensures/1», SkewProofs.length_refines, bind, Except.bind,
  SkewProofs.elements_encode _ hv.1, SkewProofs.length_encodeList,
  ← SkewModel.SkewList.length_correct hv]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {to_list_matches_list, [s]},
    requires => to_list_matches_list_requires,
    ensures => to_list_matches_list_ensures
}).
-proof(
    ~"""
simp only [«to_list_matches_list_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«to_list_matches_list_ensures/1», SkewProofs.to_list_refines _ hv.1, bind, Except.bind,
  SkewProofs.elements_encode _ hv.1]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {from_list_matches_list, [l]},
    requires => from_list_matches_list_requires,
    ensures => from_list_matches_list_ensures
}).
-proof(
    ~"""
simp only [«from_list_matches_list_requires/1»] at requires
obtain ⟨xs, rfl⟩ := SkewProofs.is_proper_sound _ requires
simp only [«from_list_matches_list_ensures/1», SkewProofs.from_list_refines, bind, Except.bind,
  SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid xs).1, SkewModel.SkewList.fromList_correct]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{name => {from_list_raises_like_erlang, [l]}, ensures => from_list_raises_like_erlang_ensures}).
-proof(
    ~"""
cases hl : Erlang.erlang.«length/1» l with
| error e =>
  have he := SkewProofs.length_error l e hl
  subst he
  have hf : Erlang.skew_list.«from_list/1» l = .error (.error (.atom "badarg")) := by
    simp [Erlang.skew_list.«from_list/1», hl, bind, Except.bind]
  simp [«from_list_raises_like_erlang_ensures/1», hf, hl, Lynx.Except.tryWith, bind, Except.bind]
| ok v =>
  obtain ⟨xs, rfl⟩ := SkewProofs.length_sound _ _ hl
  simp [«from_list_raises_like_erlang_ensures/1», SkewProofs.from_list_refines, hl, Lynx.Except.tryWith,
    bind, Except.bind]
"""
).

-law(#{
    name => {from_list_preserves_valid, [l]},
    requires => from_list_preserves_valid_requires,
    ensures => from_list_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«from_list_preserves_valid_requires/1»] at requires
obtain ⟨xs, rfl⟩ := SkewProofs.is_proper_sound _ requires
simp only [«from_list_preserves_valid_ensures/1», SkewProofs.from_list_refines, bind, Except.bind]
exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid xs)
"""
).

-law(#{
    name => {reverse_matches_lists, [s]},
    requires => reverse_matches_lists_requires,
    ensures => reverse_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«reverse_matches_lists_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«reverse_matches_lists_ensures/1», SkewProofs.reverse_refines _ hv, bind, Except.bind,
  SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1, SkewProofs.elements_encode _ hv.1,
  SkewProofs.reverse_link, SkewModel.SkewList.fromList_correct]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {reverse_preserves_valid, [s]},
    requires => reverse_preserves_valid_requires,
    ensures => reverse_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«reverse_preserves_valid_requires/1»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«reverse_preserves_valid_ensures/1», SkewProofs.reverse_refines _ hv, bind, Except.bind]
exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid _)
"""
).

-law(#{
    name => {append_matches_lists, [s1, s2]},
    requires => append_matches_lists_requires,
    ensures => append_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«append_matches_lists_requires/2», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨r1, r2⟩ := requires
obtain ⟨m1, hv1, rfl⟩ := SkewProofs.is_valid_sound _ r1
obtain ⟨m2, hv2, rfl⟩ := SkewProofs.is_valid_sound _ r2
have hsp := SkewModel.SkewList.append_spec m1 hv2
simp only [«append_matches_lists_ensures/2», SkewProofs.append_refines _ _ hv1 hv2, bind, Except.bind,
  SkewProofs.elements_encode _ hsp.1.1, SkewProofs.elements_encode _ hv1.1, SkewProofs.elements_encode _ hv2.1,
  SkewProofs.append_link, hsp.2]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {append_preserves_valid, [s1, s2]},
    requires => append_preserves_valid_requires,
    ensures => append_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«append_preserves_valid_requires/2», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨r1, r2⟩ := requires
obtain ⟨m1, hv1, rfl⟩ := SkewProofs.is_valid_sound _ r1
obtain ⟨m2, hv2, rfl⟩ := SkewProofs.is_valid_sound _ r2
simp only [«append_preserves_valid_ensures/2», SkewProofs.append_refines _ _ hv1 hv2, bind, Except.bind]
exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.append_spec m1 hv2).1
"""
).

-law(#{
    name => {foldl_matches_lists, [f, acc, s]},
    requires => foldl_matches_lists_requires,
    ensures => foldl_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «foldl_matches_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «foldl_returns/3»] at hret
cases hl : Erlang.lists.«foldl/3» D f acc (SkewProofs.encodeList m.toList) with
| ok v =>
  simp only [«foldl_matches_lists_ensures/3», bind, Except.bind, SkewProofs.foldl_agrees D f acc m hm, hl,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {foldl_raises_like_lists, [f, acc, s]},
    requires => foldl_raises_like_lists_requires,
    ensures => foldl_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «foldl_raises_like_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «foldl_finishes/3»] at hret
simp only [«foldl_raises_like_lists_ensures/3», bind, Except.bind, SkewProofs.foldl_agrees D f acc m hm,
  SkewProofs.elements_encode _ hm.1]
cases hl : Erlang.lists.«foldl/3» D f acc (SkewProofs.encodeList m.toList) with
| ok v => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {foldr_matches_lists, [f, acc, s]},
    requires => foldr_matches_lists_requires,
    ensures => foldr_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «foldr_matches_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «foldr_returns/3»] at hret
cases hl : Erlang.lists.«foldr/3» D f acc (SkewProofs.encodeList m.toList) with
| ok v =>
  simp only [«foldr_matches_lists_ensures/3», bind, Except.bind, SkewProofs.foldr_agrees D f acc m hm, hl,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {foldr_raises_like_lists, [f, acc, s]},
    requires => foldr_raises_like_lists_requires,
    ensures => foldr_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «foldr_raises_like_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «foldr_finishes/3»] at hret
simp only [«foldr_raises_like_lists_ensures/3», bind, Except.bind, SkewProofs.foldr_agrees D f acc m hm,
  SkewProofs.elements_encode _ hm.1]
cases hl : Erlang.lists.«foldr/3» D f acc (SkewProofs.encodeList m.toList) with
| ok v => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {map_matches_lists, [f, s]},
    requires => map_matches_lists_requires,
    ensures => map_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «map_matches_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «map_returns/2»] at hret
rcases SkewProofs.map_agrees D f m hm with ⟨m', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«map_matches_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {map_raises_like_lists, [f, s]},
    requires => map_raises_like_lists_requires,
    ensures => map_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «map_raises_like_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «map_finishes/2»] at hret
rcases SkewProofs.map_agrees D f m hm with ⟨m', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«map_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ =>
    simp only [«map_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
      Lynx.Except.tryWith]
    exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {map_preserves_valid, [f, s]},
    requires => map_preserves_valid_requires,
    ensures => map_preserves_valid_ensures
}).
-proof(
    ~"""
apply_law_intro «map_preserves_valid_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «map_returns/2»] at hret
rcases SkewProofs.map_agrees D f m hm with ⟨m', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«map_preserves_valid_ensures/2», bind, Except.bind, hs]
  exact SkewProofs.is_valid_encode _ hv'
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {filter_matches_lists, [f, s]},
    requires => filter_matches_lists_requires,
    ensures => filter_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «filter_matches_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «filter_returns/2»] at hret
rcases SkewProofs.filter_agrees D f m hm with ⟨r, hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«filter_matches_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid r).1, SkewModel.SkewList.fromList_correct,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {filter_raises_like_lists, [f, s]},
    requires => filter_raises_like_lists_requires,
    ensures => filter_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «filter_raises_like_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «filter_finishes/2»] at hret
rcases SkewProofs.filter_agrees D f m hm with ⟨r, hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«filter_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid r).1, SkewModel.SkewList.fromList_correct,
    SkewProofs.elements_encode _ hm.1, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ =>
    simp only [«filter_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
      Lynx.Except.tryWith]
    exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {filter_preserves_valid, [f, s]},
    requires => filter_preserves_valid_requires,
    ensures => filter_preserves_valid_ensures
}).
-proof(
    ~"""
apply_law_intro «filter_preserves_valid_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «filter_returns/2»] at hret
rcases SkewProofs.filter_agrees D f m hm with ⟨r, hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«filter_preserves_valid_ensures/2», bind, Except.bind, hs]
  exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid r)
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {last_matches_lists, [s]},
    requires => last_matches_lists_requires,
    ensures => last_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«last_matches_lists_requires/1», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hne⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1] at hne
cases hl : Erlang.lists.«last/1» (SkewProofs.encodeList m.toList) with
| ok v =>
  simp only [«last_matches_lists_ensures/1», bind, Except.bind, SkewProofs.last_agrees m hm, hl,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [SkewProofs.last_link] at hl
  cases hx : m.toList with
  | nil => rw [hx] at hne; simp [Erlang.erlang.«=/=/2», SkewProofs.encodeList, SkewProofs.encodeListOnto] at hne
  | cons y ys => rw [hx] at hl; simp [List.getLast?_cons] at hl
"""
).

-law(#{
    name => {last_raises_like_lists, [s]},
    requires => last_raises_like_lists_requires,
    ensures => last_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«last_raises_like_lists_requires/1»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«last_raises_like_lists_ensures/1», bind, Except.bind, SkewProofs.last_agrees m hm,
  SkewProofs.elements_encode _ hm.1, SkewProofs.last_link]
cases m.toList.getLast? <;> simp only [Lynx.Except.tryWith] <;> exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {member_matches_lists, [x, s]},
    requires => member_matches_lists_requires,
    ensures => member_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«member_matches_lists_requires/2»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«member_matches_lists_ensures/2», bind, Except.bind, SkewProofs.member_agrees x m hm,
  SkewProofs.elements_encode _ hm.1, SkewProofs.member_link]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {all_matches_lists, [f, s]},
    requires => all_matches_lists_requires,
    ensures => all_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «all_matches_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «all_returns/2»] at hret
cases hl : Erlang.lists.«all/2» D f (SkewProofs.encodeList m.toList) with
| ok v =>
  simp only [«all_matches_lists_ensures/2», bind, Except.bind, SkewProofs.all_agrees D f m hm, hl,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {all_raises_like_lists, [f, s]},
    requires => all_raises_like_lists_requires,
    ensures => all_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «all_raises_like_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «all_finishes/2»] at hret
simp only [«all_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.all_agrees D f m hm,
  SkewProofs.elements_encode _ hm.1]
cases hl : Erlang.lists.«all/2» D f (SkewProofs.encodeList m.toList) with
| ok v => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {any_matches_lists, [f, s]},
    requires => any_matches_lists_requires,
    ensures => any_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «any_matches_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «any_returns/2»] at hret
cases hl : Erlang.lists.«any/2» D f (SkewProofs.encodeList m.toList) with
| ok v =>
  simp only [«any_matches_lists_ensures/2», bind, Except.bind, SkewProofs.any_agrees D f m hm, hl,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {any_raises_like_lists, [f, s]},
    requires => any_raises_like_lists_requires,
    ensures => any_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «any_raises_like_lists_requires/2»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «any_finishes/2»] at hret
simp only [«any_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.any_agrees D f m hm,
  SkewProofs.elements_encode _ hm.1]
cases hl : Erlang.lists.«any/2» D f (SkewProofs.encodeList m.toList) with
| ok v => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
| error e =>
  rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ => simp only [Lynx.Except.tryWith]; exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {sublist_matches_lists, [s, len]},
    requires => sublist_matches_lists_requires,
    ensures => sublist_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«sublist_matches_lists_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hint, hge⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
cases len with
| integer n =>
  have hn : 0 ≤ n := by simpa using hge
  simp only [«sublist_matches_lists_ensures/2», bind, Except.bind, SkewProofs.sublist2_refines m hm,
    SkewProofs.elements_encode _ hm.1, SkewProofs.sublist2_link, SkewProofs.sub2, ite_eq_left hn, Functor.map,
    Except.map, SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1,
    SkewModel.SkewList.fromList_correct]
  exact Erlang.erlang.«=:=/2_self» _
| _ => simp [Erlang.erlang.«is_integer/1»] at hint
"""
).

-law(#{
    name => {sublist_raises_like_lists, [s, len]},
    requires => sublist_raises_like_lists_requires,
    ensures => sublist_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«sublist_raises_like_lists_requires/2»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«sublist_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.sublist2_refines m hm,
  SkewProofs.elements_encode _ hm.1, SkewProofs.sublist2_link]
cases hsub : SkewProofs.sub2 m.toList len with
| ok r =>
  simp only [Functor.map, Except.map, Lynx.Except.tryWith,
    SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1, SkewModel.SkewList.fromList_correct]
  exact Erlang.erlang.«=:=/2_self» _
| error x =>
  rw [SkewProofs.sub2_error _ _ _ hsub]
  simp only [Functor.map, Except.map, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {sublist_preserves_valid, [s, len]},
    requires => sublist_preserves_valid_requires,
    ensures => sublist_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«sublist_preserves_valid_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hint, hge⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
cases len with
| integer n =>
  have hn : 0 ≤ n := by simpa using hge
  simp only [«sublist_preserves_valid_ensures/2», bind, Except.bind, SkewProofs.sublist2_refines m hm,
    SkewProofs.sub2, ite_eq_left hn, Functor.map, Except.map]
  exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid _)
| _ => simp [Erlang.erlang.«is_integer/1»] at hint
"""
).

-law(#{
    name => {sublist_matches_lists_at, [s, start, len]},
    requires => sublist_matches_lists_at_requires,
    ensures => sublist_matches_lists_at_ensures
}).
-proof(
    ~"""
simp only [«sublist_matches_lists_at_requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hsi, hs1, hli, hl0⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
simp only [«sublist_matches_lists_at_ensures/3», bind, Except.bind, SkewProofs.sublist3_refines m hm,
  SkewProofs.elements_encode _ hm.1, SkewProofs.sublist3_link]
cases hsub : SkewProofs.sub3 m.toList start len with
| ok r =>
  simp only [Functor.map, Except.map, SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1,
    SkewModel.SkewList.fromList_correct]
  exact Erlang.erlang.«=:=/2_self» _
| error x =>
  exfalso
  cases start with
  | integer s =>
    cases len with
    | integer n =>
      have h1 : 1 ≤ s := by simpa using hs1
      have h2 : 0 ≤ n := by simpa using hl0
      simp only [SkewProofs.sub3, SkewProofs.sub2, ite_eq_left h1, ite_eq_left h2] at hsub
      split at hsub <;> cases hsub
    | _ => simp [Erlang.erlang.«is_integer/1»] at hli
  | _ => simp [Erlang.erlang.«is_integer/1»] at hsi
"""
).

-law(#{
    name => {sublist_raises_like_lists_at, [s, start, len]},
    requires => sublist_raises_like_lists_at_requires,
    ensures => sublist_raises_like_lists_at_ensures
}).
-proof(
    ~"""
simp only [«sublist_raises_like_lists_at_requires/3»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp only [«sublist_raises_like_lists_at_ensures/3», bind, Except.bind, SkewProofs.sublist3_refines m hm,
  SkewProofs.elements_encode _ hm.1, SkewProofs.sublist3_link]
cases hsub : SkewProofs.sub3 m.toList start len with
| ok r =>
  simp only [Functor.map, Except.map, Lynx.Except.tryWith,
    SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1, SkewModel.SkewList.fromList_correct]
  exact Erlang.erlang.«=:=/2_self» _
| error x =>
  rw [SkewProofs.sub3_error _ _ _ _ hsub]
  simp only [Functor.map, Except.map, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {sublist_preserves_valid_at, [s, start, len]},
    requires => sublist_preserves_valid_at_requires,
    ensures => sublist_preserves_valid_at_ensures
}).
-proof(
    ~"""
simp only [«sublist_preserves_valid_at_requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hsi, hs1, hli, hl0⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
simp only [«sublist_preserves_valid_at_ensures/3», bind, Except.bind, SkewProofs.sublist3_refines m hm]
cases hsub : SkewProofs.sub3 m.toList start len with
| ok r =>
  simp only [Functor.map, Except.map]
  exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid _)
| error x =>
  exfalso
  cases start with
  | integer s =>
    cases len with
    | integer n =>
      have h1 : 1 ≤ s := by simpa using hs1
      have h2 : 0 ≤ n := by simpa using hl0
      simp only [SkewProofs.sub3, SkewProofs.sub2, ite_eq_left h1, ite_eq_left h2] at hsub
      split at hsub <;> cases hsub
    | _ => simp [Erlang.erlang.«is_integer/1»] at hli
  | _ => simp [Erlang.erlang.«is_integer/1»] at hsi
"""
).

-law(#{
    name => {split_matches_lists, [n, s]},
    requires => split_matches_lists_requires,
    ensures => split_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«split_matches_lists_requires/2»] at requires
obtain ⟨k, m, rfl, hv, rfl, h0, h1⟩ := SkewProofs.valid_in_range0_sound _ _ requires
rcases SkewProofs.split_agrees m hv (.integer k) with ⟨j, m', hv', hl', hs, hl⟩ | ⟨hs, hl⟩
· simp only [«split_matches_lists_ensures/2», bind, Except.bind, hs, hl,
    SkewProofs.elements_encode _ hv.1, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1, SkewModel.SkewList.fromList_correct, hl']
  exact Erlang.erlang.«=:=/2_self» _
· have := SkewModel.SkewList.length_correct hv
  rw [SkewProofs.split_link] at hl
  simp [show 0 ≤ k ∧ k ≤ (m.toList.length : Int) by omega] at hl
"""
).

-law(#{
    name => {split_raises_like_lists, [n, s]},
    requires => split_raises_like_lists_requires,
    ensures => split_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«split_raises_like_lists_requires/2»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
rcases SkewProofs.split_agrees m hm n with ⟨j, m', hv', hl', hs, hl⟩ | ⟨hs, hl⟩
· simp only [«split_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
    Lynx.Except.tryWith, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ (SkewModel.SkewList.fromList_valid _).1, SkewModel.SkewList.fromList_correct, hl']
  exact Erlang.erlang.«=:=/2_self» _
· simp only [«split_raises_like_lists_ensures/2», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
    Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {split_preserves_valid, [n, s]},
    requires => split_preserves_valid_requires,
    ensures => split_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«split_preserves_valid_requires/2»] at requires
obtain ⟨k, m, rfl, hv, rfl, h0, h1⟩ := SkewProofs.valid_in_range0_sound _ _ requires
rcases SkewProofs.split_agrees m hv (.integer k) with ⟨j, m', hv', hl', hs, hl⟩ | ⟨hs, hl⟩
· simp only [«split_preserves_valid_ensures/2», bind, Except.bind, hs,
    SkewProofs.is_valid_encode _ (SkewModel.SkewList.fromList_valid _), SkewProofs.is_valid_encode _ hv']
  rfl
· have := SkewModel.SkewList.length_correct hv
  rw [SkewProofs.split_link] at hl
  simp [show 0 ≤ k ∧ k ≤ (m.toList.length : Int) by omega] at hl
"""
).

-law(#{
    name => {duplicate_matches_lists, [n, x]},
    requires => duplicate_matches_lists_requires,
    ensures => duplicate_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«duplicate_matches_lists_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hint, hge⟩ := requires
cases n with
| integer k =>
  have hk : 0 ≤ k := by simpa using hge
  have hs := SkewModel.SkewList.duplicate_spec k.toNat x
  simp only [«duplicate_matches_lists_ensures/2», bind, Except.bind, SkewProofs.duplicate_refines,
    SkewProofs.duplicate_link, ite_eq_left hk, SkewProofs.elements_encode _ hs.1.1, hs.2]
  exact Erlang.erlang.«=:=/2_self» _
| _ => simp [Erlang.erlang.«is_integer/1»] at hint
"""
).

-law(#{
    name => {duplicate_raises_like_lists, [n, x]},
    requires => duplicate_raises_like_lists_requires,
    ensures => duplicate_raises_like_lists_ensures
}).
-proof(
    ~"""
cases n with
| integer k =>
  by_cases hk : 0 ≤ k
  · have hs := SkewModel.SkewList.duplicate_spec k.toNat x
    simp only [«duplicate_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.duplicate_refines,
      SkewProofs.duplicate_link, ite_eq_left hk, Lynx.Except.tryWith, SkewProofs.elements_encode _ hs.1.1, hs.2]
    exact Erlang.erlang.«=:=/2_self» _
  · simp only [«duplicate_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.duplicate_refines,
      SkewProofs.duplicate_link, ite_eq_right hk, Lynx.Except.tryWith]
    exact Erlang.erlang.«=:=/2_self» _
| _ =>
  simp only [«duplicate_raises_like_lists_ensures/2», bind, Except.bind, SkewProofs.duplicate_refines,
    SkewProofs.duplicate_link, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {duplicate_preserves_valid, [n, x]},
    requires => duplicate_preserves_valid_requires,
    ensures => duplicate_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«duplicate_preserves_valid_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hint, hge⟩ := requires
cases n with
| integer k =>
  have hk : 0 ≤ k := by simpa using hge
  simp only [«duplicate_preserves_valid_ensures/2», bind, Except.bind, SkewProofs.duplicate_refines, ite_eq_left hk]
  exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.duplicate_spec k.toNat x).1
| _ => simp [Erlang.erlang.«is_integer/1»] at hint
"""
).

-law(#{
    name => {zip_matches_lists, [s1, s2]},
    requires => zip_matches_lists_requires,
    ensures => zip_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«zip_matches_lists_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv1, hv2, hlen⟩ := requires
obtain ⟨m1, hm1, rfl⟩ := SkewProofs.is_valid_sound _ hv1
obtain ⟨m2, hm2, rfl⟩ := SkewProofs.is_valid_sound _ hv2
have hl : m1.len = m2.len := by
  simp only [SkewProofs.length_refines, bind, Except.bind, Erlang.erlang.«=:=/2_integers»] at hlen
  by_cases h : (m1.len : Int) = m2.len
  · omega
  · simp [h] at hlen
rcases SkewProofs.zip_agrees m1 m2 hm1 hm2 with ⟨_, hz, hs, hl'⟩ | ⟨hs, _⟩
· simp only [«zip_matches_lists_ensures/2», bind, Except.bind, hs, hl', SkewProofs.elements_encode _ hz.1,
    SkewProofs.elements_encode _ hm1.1, SkewProofs.elements_encode _ hm2.1]
  exact Erlang.erlang.«=:=/2_self» _
· rw [SkewProofs.zip_refines m1 m2 hm1 hm2, ite_eq_left hl] at hs; cases hs
"""
).

-law(#{
    name => {zip_raises_like_lists, [s1, s2]},
    requires => zip_raises_like_lists_requires,
    ensures => zip_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«zip_raises_like_lists_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv1, hv2⟩ := requires
obtain ⟨m1, hm1, rfl⟩ := SkewProofs.is_valid_sound _ hv1
obtain ⟨m2, hm2, rfl⟩ := SkewProofs.is_valid_sound _ hv2
rcases SkewProofs.zip_agrees m1 m2 hm1 hm2 with ⟨_, hz, hs, hl'⟩ | ⟨hs, hl'⟩
· simp only [«zip_raises_like_lists_ensures/2», bind, Except.bind, hs, hl', Lynx.Except.tryWith,
    SkewProofs.elements_encode _ hz.1, SkewProofs.elements_encode _ hm1.1, SkewProofs.elements_encode _ hm2.1]
  exact Erlang.erlang.«=:=/2_self» _
· simp only [«zip_raises_like_lists_ensures/2», bind, Except.bind, hs, hl', Lynx.Except.tryWith,
    SkewProofs.elements_encode _ hm1.1, SkewProofs.elements_encode _ hm2.1]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {zip_preserves_valid, [s1, s2]},
    requires => zip_preserves_valid_requires,
    ensures => zip_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«zip_preserves_valid_requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv1, hv2, hlen⟩ := requires
obtain ⟨m1, hm1, rfl⟩ := SkewProofs.is_valid_sound _ hv1
obtain ⟨m2, hm2, rfl⟩ := SkewProofs.is_valid_sound _ hv2
have hl : m1.len = m2.len := by
  simp only [SkewProofs.length_refines, bind, Except.bind, Erlang.erlang.«=:=/2_integers»] at hlen
  by_cases h : (m1.len : Int) = m2.len
  · omega
  · simp [h] at hlen
rcases SkewProofs.zip_agrees m1 m2 hm1 hm2 with ⟨_, hz, hs, hl'⟩ | ⟨hs, _⟩
· simp only [«zip_preserves_valid_ensures/2», bind, Except.bind, hs]
  exact SkewProofs.is_valid_encode _ hz
· rw [SkewProofs.zip_refines m1 m2 hm1 hm2, ite_eq_left hl] at hs; cases hs
"""
).

-law(#{
    name => {unzip_matches_lists, [s]},
    requires => unzip_matches_lists_requires,
    ensures => unzip_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«unzip_matches_lists_requires/1», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hap⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1] at hap
have hsome := SkewProofs.all_pairs_sound _ hap
rcases SkewProofs.unzip_agrees m hm with ⟨as, bs, ps, va, vb, hps, ea, eb, hs, hl⟩ | ⟨hnone, _, _⟩
· simp only [«unzip_matches_lists_ensures/1», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
    SkewProofs.elements_encode _ va.1, SkewProofs.elements_encode _ vb.1, ea, eb]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hnone] at hsome; cases hsome
"""
).

-law(#{
    name => {unzip_raises_like_lists, [s]},
    requires => unzip_raises_like_lists_requires,
    ensures => unzip_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«unzip_raises_like_lists_requires/1»] at requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ requires
rcases SkewProofs.unzip_agrees m hm with ⟨as, bs, ps, va, vb, hps, ea, eb, hs, hl⟩ | ⟨_, hs, hl⟩
· simp only [«unzip_raises_like_lists_ensures/1», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
    Lynx.Except.tryWith, SkewProofs.elements_encode _ va.1, SkewProofs.elements_encode _ vb.1, ea, eb]
  exact Erlang.erlang.«=:=/2_self» _
· simp only [«unzip_raises_like_lists_ensures/1», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
    Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {unzip_preserves_valid, [s]},
    requires => unzip_preserves_valid_requires,
    ensures => unzip_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«unzip_preserves_valid_requires/1», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hv, hap⟩ := requires
obtain ⟨m, hm, rfl⟩ := SkewProofs.is_valid_sound _ hv
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1] at hap
have hsome := SkewProofs.all_pairs_sound _ hap
rcases SkewProofs.unzip_agrees m hm with ⟨as, bs, ps, va, vb, hps, ea, eb, hs, hl⟩ | ⟨hnone, _, _⟩
· simp only [«unzip_preserves_valid_ensures/1», bind, Except.bind, hs, SkewProofs.is_valid_encode _ va,
    SkewProofs.is_valid_encode _ vb]
  rfl
· rw [hnone] at hsome; cases hsome
"""
).

-law(#{
    name => {mapfoldl_matches_lists, [f, acc, s]},
    requires => mapfoldl_matches_lists_requires,
    ensures => mapfoldl_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldl_matches_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldl_returns/3»] at hret
rcases SkewProofs.mapfoldl_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldl_matches_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {mapfoldl_raises_like_lists, [f, acc, s]},
    requires => mapfoldl_raises_like_lists_requires,
    ensures => mapfoldl_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldl_raises_like_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldl_finishes/3»] at hret
rcases SkewProofs.mapfoldl_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldl_raises_like_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ =>
    simp only [«mapfoldl_raises_like_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
      Lynx.Except.tryWith]
    exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {mapfoldl_preserves_valid, [f, acc, s]},
    requires => mapfoldl_preserves_valid_requires,
    ensures => mapfoldl_preserves_valid_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldl_preserves_valid_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldl_returns/3»] at hret
rcases SkewProofs.mapfoldl_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldl_preserves_valid_ensures/3», bind, Except.bind, hs]
  exact SkewProofs.is_valid_encode _ hv'
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {mapfoldr_matches_lists, [f, acc, s]},
    requires => mapfoldr_matches_lists_requires,
    ensures => mapfoldr_matches_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldr_matches_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldr_returns/3»] at hret
rcases SkewProofs.mapfoldr_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldr_matches_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{
    name => {mapfoldr_raises_like_lists, [f, acc, s]},
    requires => mapfoldr_raises_like_lists_requires,
    ensures => mapfoldr_raises_like_lists_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldr_raises_like_lists_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldr_finishes/3»] at hret
rcases SkewProofs.mapfoldr_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldr_raises_like_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hv'.1,
    SkewProofs.elements_encode _ hm.1, Lynx.Except.tryWith]
  exact Erlang.erlang.«=:=/2_self» _
· rw [hl] at hret
  cases e with
  | exhausted => simp [Lynx.Except.tryWith] at hret
  | _ =>
    simp only [«mapfoldr_raises_like_lists_ensures/3», bind, Except.bind, hs, hl, SkewProofs.elements_encode _ hm.1,
      Lynx.Except.tryWith]
    exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {mapfoldr_preserves_valid, [f, acc, s]},
    requires => mapfoldr_preserves_valid_requires,
    ensures => mapfoldr_preserves_valid_ensures
}).
-proof(
    ~"""
apply_law_intro «mapfoldr_preserves_valid_requires/3»
simp only [bind, Except.bind, SkewProofs.elements_encode _ hm.1, «mapfoldr_returns/3»] at hret
rcases SkewProofs.mapfoldr_agrees D f acc m hm with ⟨m', a', hv', hs, hl⟩ | ⟨e, hs, hl⟩
· simp only [«mapfoldr_preserves_valid_ensures/3», bind, Except.bind, hs]
  exact SkewProofs.is_valid_encode _ hv'
· rw [hl] at hret
  cases e <;> simp [Lynx.Except.tryWith, pure, Except.pure] at hret
"""
).

-law(#{name => {obs_samples_reachable, []}, ensures => obs_samples_reachable_ensures}).
-proof(
    ~"""
rfl
"""
).

-law(#{
    name => {equal_iff_elements_equal, [s1, s2]},
    requires => equal_iff_elements_equal_requires,
    ensures => equal_iff_elements_equal_ensures
}).
-proof(
    ~"""
simp only [«equal_iff_elements_equal_requires/2», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨r1, r2⟩ := requires
obtain ⟨m1, hv1, rfl⟩ := SkewProofs.is_valid_sound _ r1
obtain ⟨m2, hv2, rfl⟩ := SkewProofs.is_valid_sound _ r2
have key := SkewProofs.exactEq_encode m1 m2 hv1 hv2
simp only [«equal_iff_elements_equal_ensures/2», bind, Except.bind, SkewProofs.elements_encode _ hv1.1,
  SkewProofs.elements_encode _ hv2.1]
by_cases hc : SkewProofs.ExactEq (SkewProofs.encodeList m1.toList) (SkewProofs.encodeList m2.toList)
· have hs := key.mpr hc
  simp only [SkewProofs.ExactEq] at hc hs
  simp [Erlang.erlang.«=:=/2», hc, hs]
· have hs : ¬ SkewProofs.ExactEq (SkewProofs.encode m1) (SkewProofs.encode m2) := fun h => hc (key.mp h)
  simp only [SkewProofs.ExactEq] at hc hs
  simp [Erlang.erlang.«=:=/2», hc, hs]
"""
).

-law(#{
    name => {obs_hd_cons, [x, s]}, requires => obs_hd_cons_requires, ensures => obs_hd_cons_ensures
}).
-proof(
    ~"""
simp only [«obs_hd_cons_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
have hv' := SkewModel.SkewList.cons_valid x hv
simp only [«obs_hd_cons_ensures/2», SkewProofs.cons_refines, bind, Except.bind,
  SkewProofs.hd_refines _ hv'.1, SkewModel.SkewList.hd_correct, SkewModel.SkewList.cons_correct,
  SkewModel.List.hdE, Except.mapError]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {obs_tl_cons, [x, s]}, requires => obs_tl_cons_requires, ensures => obs_tl_cons_ensures
}).
-proof(
    ~"""
simp only [«obs_tl_cons_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
have hv' := SkewModel.SkewList.cons_valid x hv
simp only [«obs_tl_cons_ensures/2», SkewProofs.cons_refines, bind, Except.bind, SkewProofs.tl_refines _ hv',
  SkewModel.SkewList.tl_cons, Except.map, Except.mapError]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {obs_length_cons, [x, s]},
    requires => obs_length_cons_requires,
    ensures => obs_length_cons_ensures
}).
-proof(
    ~"""
simp only [«obs_length_cons_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
simp [«obs_length_cons_ensures/2», SkewProofs.cons_refines, bind, Except.bind,
  SkewProofs.length_refines, SkewModel.SkewList.cons]
"""
).

-law(#{
    name => {nth_matches_lists, [n, s]},
    requires => nth_matches_lists_requires,
    ensures => nth_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«nth_matches_lists_requires/2»] at requires
obtain ⟨k, m, rfl, hv, rfl, h1, h2⟩ := SkewProofs.valid_in_range_sound _ _ requires
have hc := SkewModel.SkewList.nth_correct hv k
have hlen := SkewModel.SkewList.length_correct hv
have hi : (k - 1).toNat < m.toList.length := by omega
obtain ⟨y, hy⟩ : ∃ y, SkewModel.List.nthE k m.toList = .ok y :=
  ⟨_, by rw [SkewModel.List.nthE_spec, ite_eq_left h1, List.getElem?_eq_getElem hi]⟩
simp only [«nth_matches_lists_ensures/2», SkewProofs.nth_refines _ _ hv, hc, hy, Except.mapError, bind,
  Except.bind, SkewProofs.elements_encode _ hv.1, SkewProofs.nth_link]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {nth_raises_like_lists, [n, s]},
    requires => nth_raises_like_lists_requires,
    ensures => nth_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«nth_raises_like_lists_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
have hc := SkewModel.SkewList.nth_correct hv
cases n with
| integer k =>
  simp only [«nth_raises_like_lists_ensures/2», SkewProofs.nth_refines _ _ hv, hc, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.nth_link]
  cases SkewModel.List.nthE k m.toList with
  | ok y => simp [Except.mapError, Lynx.Except.tryWith]
  | error e => cases e <;> simp [Except.mapError, Lynx.Except.tryWith, SkewProofs.encodeError]
| _ =>
  simp [«nth_raises_like_lists_ensures/2», SkewProofs.nth_refines _ _ hv, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.nth_link, Lynx.Except.tryWith]
"""
).

-law(#{
    name => {update_matches_ref_update, [n, x, s]},
    requires => update_matches_ref_update_requires,
    ensures => update_matches_ref_update_ensures
}).
-proof(
    ~"""
simp only [«update_matches_ref_update_requires/3»] at requires
obtain ⟨k, m, rfl, hv, rfl, h1, h2⟩ := SkewProofs.valid_in_range_sound _ _ requires
obtain ⟨m', hu⟩ : ∃ m', m.update k x = .ok m' := ⟨_, by simp [SkewModel.SkewList.update, h1, h2]; rfl⟩
have hv' := SkewModel.SkewList.update_valid hv hu
have hc := SkewModel.SkewList.update_correct hv k x
rw [hu] at hc
simp only [Except.map] at hc
simp only [«update_matches_ref_update_ensures/3», SkewProofs.update_refines _ _ _ hv, hu, Except.map,
  Except.mapError, bind, Except.bind, SkewProofs.elements_encode _ hv'.1, SkewProofs.elements_encode _ hv.1,
  SkewProofs.ref_update_link, ← hc]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {update_raises_like_ref_update, [n, x, s]},
    requires => update_raises_like_ref_update_requires,
    ensures => update_raises_like_ref_update_ensures
}).
-proof(
    ~"""
simp only [«update_raises_like_ref_update_requires/3»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
cases n with
| integer k =>
  have hc := SkewModel.SkewList.update_correct hv k x
  simp only [«update_raises_like_ref_update_ensures/3», SkewProofs.update_refines _ _ _ hv, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.ref_update_link]
  cases hu : m.update k x with
  | ok m' =>
    have hv' := SkewModel.SkewList.update_valid hv hu
    rw [hu] at hc
    simp only [Except.map] at hc
    simp [← hc, Except.map, Except.mapError, Lynx.Except.tryWith, SkewProofs.elements_encode _ hv'.1, bind,
      Except.bind]
  | error e =>
    rw [hu] at hc
    simp only [Except.map] at hc
    cases e <;> simp [← hc, Except.map, Except.mapError, Lynx.Except.tryWith, SkewProofs.encodeError]
| _ =>
  simp [«update_raises_like_ref_update_ensures/3», SkewProofs.update_refines _ _ _ hv, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.ref_update_link, Lynx.Except.tryWith]
"""
).

-law(#{
    name => {update_preserves_valid, [n, x, s]},
    requires => update_preserves_valid_requires,
    ensures => update_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«update_preserves_valid_requires/3»] at requires
obtain ⟨k, m, rfl, hv, rfl, h1, h2⟩ := SkewProofs.valid_in_range_sound _ _ requires
obtain ⟨m', hu⟩ : ∃ m', m.update k x = .ok m' := ⟨_, by simp [SkewModel.SkewList.update, h1, h2]; rfl⟩
simp only [«update_preserves_valid_ensures/3», SkewProofs.update_refines _ _ _ hv, hu, Except.map,
  Except.mapError, bind, Except.bind]
exact SkewProofs.is_valid_encode _ (SkewModel.SkewList.update_valid hv hu)
"""
).

-law(#{
    name => {obs_nth_1_is_hd, [s]},
    requires => obs_nth_1_is_hd_requires,
    ensures => obs_nth_1_is_hd_ensures
}).
-proof(
    ~"""
simp only [«obs_nth_1_is_hd_requires/1», Lynx.Term.true] at requires
rw [Lynx.Except.andAlso_eq_true] at requires
obtain ⟨hvalid, hpos⟩ := requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ hvalid
simp [SkewProofs.length_refines, bind, Except.bind] at hpos
have hlen := SkewModel.SkewList.length_correct hv
obtain ⟨y, ys, hys⟩ : ∃ y ys, m.toList = y :: ys := by
  cases h : m.toList with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons y ys => exact ⟨y, ys, rfl⟩
simp only [«obs_nth_1_is_hd_ensures/1», SkewProofs.nth_refines _ _ hv, SkewModel.SkewList.nth_correct hv,
  hys, SkewModel.List.nthE_one, SkewProofs.hd_refines _ hv.1, SkewModel.SkewList.hd_correct,
  SkewModel.List.hdE, Except.mapError, bind, Except.bind]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {nthtail_matches_lists, [n, s]},
    requires => nthtail_matches_lists_requires,
    ensures => nthtail_matches_lists_ensures
}).
-proof(
    ~"""
simp only [«nthtail_matches_lists_requires/2»] at requires
obtain ⟨k, m, rfl, hv, rfl, h0, h1⟩ := SkewProofs.valid_in_range0_sound _ _ requires
obtain ⟨m', hm', hv', _⟩ := SkewModel.SkewList.nthtail_spec hv h0 h1
have hc := SkewModel.SkewList.nthtail_correct hv k
rw [hm'] at hc
simp only [Except.map] at hc
simp only [«nthtail_matches_lists_ensures/2», SkewProofs.nthtail_refines _ _ hv, hm', Except.map,
  Except.mapError, bind, Except.bind, SkewProofs.elements_encode _ hv'.1, SkewProofs.elements_encode _ hv.1,
  SkewProofs.nthtail_link, ← hc]
exact Erlang.erlang.«=:=/2_self» _
"""
).

-law(#{
    name => {nthtail_raises_like_lists, [n, s]},
    requires => nthtail_raises_like_lists_requires,
    ensures => nthtail_raises_like_lists_ensures
}).
-proof(
    ~"""
simp only [«nthtail_raises_like_lists_requires/2»] at requires
obtain ⟨m, hv, rfl⟩ := SkewProofs.is_valid_sound _ requires
cases n with
| integer k =>
  have hc := SkewModel.SkewList.nthtail_correct hv k
  simp only [«nthtail_raises_like_lists_ensures/2», SkewProofs.nthtail_refines _ _ hv, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.nthtail_link]
  cases hu : m.nthtail k with
  | ok m' =>
    have hv' := SkewModel.SkewList.nthtail_valid hv hu
    rw [hu] at hc
    simp only [Except.map] at hc
    simp [← hc, Except.map, Except.mapError, Lynx.Except.tryWith, SkewProofs.elements_encode _ hv'.1, bind,
      Except.bind]
  | error e =>
    rw [hu] at hc
    simp only [Except.map] at hc
    cases e <;> simp [← hc, Except.map, Except.mapError, Lynx.Except.tryWith, SkewProofs.encodeError]
| _ =>
  simp [«nthtail_raises_like_lists_ensures/2», SkewProofs.nthtail_refines _ _ hv, bind, Except.bind,
    SkewProofs.elements_encode _ hv.1, SkewProofs.nthtail_link, Lynx.Except.tryWith]
"""
).

-law(#{
    name => {nthtail_preserves_valid, [n, s]},
    requires => nthtail_preserves_valid_requires,
    ensures => nthtail_preserves_valid_ensures
}).
-proof(
    ~"""
simp only [«nthtail_preserves_valid_requires/2»] at requires
obtain ⟨k, m, rfl, hv, rfl, h0, h1⟩ := SkewProofs.valid_in_range0_sound _ _ requires
obtain ⟨m', hm', hv', _⟩ := SkewModel.SkewList.nthtail_spec hv h0 h1
simp only [«nthtail_preserves_valid_ensures/2», SkewProofs.nthtail_refines _ _ hv, hm', Except.map,
  Except.mapError, bind, Except.bind]
exact SkewProofs.is_valid_encode _ hv'
"""
).

%% Predicates

new_matches_list_ensures() -> elements(skew_list:new()) =:= [].

new_preserves_valid_ensures() -> is_valid(skew_list:new()).

cons_matches_list_requires(_X, S) -> is_valid(S).
cons_matches_list_ensures(X, S) -> elements(skew_list:cons(X, S)) =:= [X | elements(S)].

cons_preserves_valid_requires(_X, S) -> is_valid(S).
cons_preserves_valid_ensures(X, S) -> is_valid(skew_list:cons(X, S)).

hd_matches_erlang_requires(S) -> is_valid(S) andalso skew_list:length(S) > 0.
hd_matches_erlang_ensures(S) -> skew_list:hd(S) =:= erlang:hd(elements(S)).

hd_raises_like_erlang_requires(S) -> is_valid(S).
hd_raises_like_erlang_ensures(S) ->
    (try skew_list:hd(S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try erlang:hd(elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

tl_matches_erlang_requires(S) -> is_valid(S) andalso skew_list:length(S) > 0.
tl_matches_erlang_ensures(S) -> elements(skew_list:tl(S)) =:= erlang:tl(elements(S)).

tl_raises_like_erlang_requires(S) -> is_valid(S).
tl_raises_like_erlang_ensures(S) ->
    (try skew_list:tl(S) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try erlang:tl(elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

tl_preserves_valid_requires(S) -> is_valid(S) andalso skew_list:length(S) > 0.
tl_preserves_valid_ensures(S) -> is_valid(skew_list:tl(S)).

length_matches_erlang_requires(S) -> is_valid(S).
length_matches_erlang_ensures(S) -> skew_list:length(S) =:= erlang:length(elements(S)).

to_list_matches_list_requires(S) -> is_valid(S).
to_list_matches_list_ensures(S) -> skew_list:to_list(S) =:= elements(S).

from_list_matches_list_requires(L) -> is_proper(L).
from_list_matches_list_ensures(L) -> elements(skew_list:from_list(L)) =:= L.

from_list_raises_like_erlang_ensures(L) ->
    (try skew_list:from_list(L) of
        _ -> ok
    catch
        C:R -> {C, R}
    end) =:=
        (try erlang:length(L) of
            _ -> ok
        catch
            C:R -> {C, R}
        end).

from_list_preserves_valid_requires(L) -> is_proper(L).
from_list_preserves_valid_ensures(L) -> is_valid(skew_list:from_list(L)).

reverse_matches_lists_requires(S) -> is_valid(S).
reverse_matches_lists_ensures(S) ->
    elements(skew_list:reverse(S)) =:= lists:reverse(elements(S)).

reverse_preserves_valid_requires(S) -> is_valid(S).
reverse_preserves_valid_ensures(S) -> is_valid(skew_list:reverse(S)).

append_matches_lists_requires(S1, S2) -> is_valid(S1) andalso is_valid(S2).
append_matches_lists_ensures(S1, S2) ->
    elements(skew_list:append(S1, S2)) =:= lists:append(elements(S1), elements(S2)).

append_preserves_valid_requires(S1, S2) -> is_valid(S1) andalso is_valid(S2).
append_preserves_valid_ensures(S1, S2) -> is_valid(skew_list:append(S1, S2)).

foldl_matches_lists_requires(F, Acc, S) ->
    is_valid(S) andalso foldl_returns(F, Acc, elements(S)).
foldl_matches_lists_ensures(F, Acc, S) ->
    skew_list:foldl(F, Acc, S) =:= lists:foldl(F, Acc, elements(S)).

foldl_raises_like_lists_requires(F, Acc, S) ->
    is_valid(S) andalso foldl_finishes(F, Acc, elements(S)).
foldl_raises_like_lists_ensures(F, Acc, S) ->
    (try skew_list:foldl(F, Acc, S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:foldl(F, Acc, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

foldr_matches_lists_requires(F, Acc, S) ->
    is_valid(S) andalso foldr_returns(F, Acc, elements(S)).
foldr_matches_lists_ensures(F, Acc, S) ->
    skew_list:foldr(F, Acc, S) =:= lists:foldr(F, Acc, elements(S)).

foldr_raises_like_lists_requires(F, Acc, S) ->
    is_valid(S) andalso foldr_finishes(F, Acc, elements(S)).
foldr_raises_like_lists_ensures(F, Acc, S) ->
    (try skew_list:foldr(F, Acc, S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:foldr(F, Acc, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

map_matches_lists_requires(F, S) -> is_valid(S) andalso map_returns(F, elements(S)).
map_matches_lists_ensures(F, S) ->
    elements(skew_list:map(F, S)) =:= lists:map(F, elements(S)).

map_raises_like_lists_requires(F, S) -> is_valid(S) andalso map_finishes(F, elements(S)).
map_raises_like_lists_ensures(F, S) ->
    (try skew_list:map(F, S) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:map(F, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

map_preserves_valid_requires(F, S) -> is_valid(S) andalso map_returns(F, elements(S)).
map_preserves_valid_ensures(F, S) -> is_valid(skew_list:map(F, S)).

filter_matches_lists_requires(F, S) -> is_valid(S) andalso filter_returns(F, elements(S)).
filter_matches_lists_ensures(F, S) ->
    elements(skew_list:filter(F, S)) =:= lists:filter(F, elements(S)).

filter_raises_like_lists_requires(F, S) -> is_valid(S) andalso filter_finishes(F, elements(S)).
filter_raises_like_lists_ensures(F, S) ->
    (try skew_list:filter(F, S) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:filter(F, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

filter_preserves_valid_requires(F, S) -> is_valid(S) andalso filter_returns(F, elements(S)).
filter_preserves_valid_ensures(F, S) -> is_valid(skew_list:filter(F, S)).

last_matches_lists_requires(S) -> is_valid(S) andalso elements(S) =/= [].
last_matches_lists_ensures(S) -> skew_list:last(S) =:= lists:last(elements(S)).

last_raises_like_lists_requires(S) -> is_valid(S).
last_raises_like_lists_ensures(S) ->
    (try skew_list:last(S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:last(elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

member_matches_lists_requires(_X, S) -> is_valid(S).
member_matches_lists_ensures(X, S) -> skew_list:member(X, S) =:= lists:member(X, elements(S)).

all_matches_lists_requires(F, S) -> is_valid(S) andalso all_returns(F, elements(S)).
all_matches_lists_ensures(F, S) -> skew_list:all(F, S) =:= lists:all(F, elements(S)).

all_raises_like_lists_requires(F, S) -> is_valid(S) andalso all_finishes(F, elements(S)).
all_raises_like_lists_ensures(F, S) ->
    (try skew_list:all(F, S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:all(F, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

any_matches_lists_requires(F, S) -> is_valid(S) andalso any_returns(F, elements(S)).
any_matches_lists_ensures(F, S) -> skew_list:any(F, S) =:= lists:any(F, elements(S)).

any_raises_like_lists_requires(F, S) -> is_valid(S) andalso any_finishes(F, elements(S)).
any_raises_like_lists_ensures(F, S) ->
    (try skew_list:any(F, S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:any(F, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

sublist_matches_lists_requires(S, Len) -> is_valid(S) andalso is_integer(Len) andalso Len >= 0.
sublist_matches_lists_ensures(S, Len) ->
    elements(skew_list:sublist(S, Len)) =:= lists:sublist(elements(S), Len).

sublist_raises_like_lists_requires(S, _Len) -> is_valid(S).
sublist_raises_like_lists_ensures(S, Len) ->
    (try skew_list:sublist(S, Len) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:sublist(elements(S), Len) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

sublist_preserves_valid_requires(S, Len) -> is_valid(S) andalso is_integer(Len) andalso Len >= 0.
sublist_preserves_valid_ensures(S, Len) -> is_valid(skew_list:sublist(S, Len)).

sublist_matches_lists_at_requires(S, Start, Len) ->
    is_valid(S) andalso is_integer(Start) andalso Start >= 1 andalso is_integer(Len) andalso
        Len >= 0.
sublist_matches_lists_at_ensures(S, Start, Len) ->
    elements(skew_list:sublist(S, Start, Len)) =:= lists:sublist(elements(S), Start, Len).

sublist_raises_like_lists_at_requires(S, _Start, _Len) -> is_valid(S).
sublist_raises_like_lists_at_ensures(S, Start, Len) ->
    (try skew_list:sublist(S, Start, Len) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:sublist(elements(S), Start, Len) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

sublist_preserves_valid_at_requires(S, Start, Len) ->
    is_valid(S) andalso is_integer(Start) andalso Start >= 1 andalso is_integer(Len) andalso
        Len >= 0.
sublist_preserves_valid_at_ensures(S, Start, Len) -> is_valid(skew_list:sublist(S, Start, Len)).

split_matches_lists_requires(N, S) -> valid_in_range0(N, S).
split_matches_lists_ensures(N, S) ->
    {P, Q} = skew_list:split(N, S),
    {elements(P), elements(Q)} =:= lists:split(N, elements(S)).

split_raises_like_lists_requires(_N, S) -> is_valid(S).
split_raises_like_lists_ensures(N, S) ->
    (try skew_list:split(N, S) of
        {P, Q} -> {ok, {elements(P), elements(Q)}}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:split(N, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

split_preserves_valid_requires(N, S) -> valid_in_range0(N, S).
split_preserves_valid_ensures(N, S) ->
    {P, Q} = skew_list:split(N, S),
    is_valid(P) andalso is_valid(Q).

duplicate_matches_lists_requires(N, _X) -> is_integer(N) andalso N >= 0.
duplicate_matches_lists_ensures(N, X) ->
    elements(skew_list:duplicate(N, X)) =:= lists:duplicate(N, X).

duplicate_raises_like_lists_requires(_N, _X) -> true.
duplicate_raises_like_lists_ensures(N, X) ->
    (try skew_list:duplicate(N, X) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:duplicate(N, X) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

duplicate_preserves_valid_requires(N, _X) -> is_integer(N) andalso N >= 0.
duplicate_preserves_valid_ensures(N, X) -> is_valid(skew_list:duplicate(N, X)).

zip_matches_lists_requires(S1, S2) ->
    is_valid(S1) andalso is_valid(S2) andalso skew_list:length(S1) =:= skew_list:length(S2).
zip_matches_lists_ensures(S1, S2) ->
    elements(skew_list:zip(S1, S2)) =:= lists:zip(elements(S1), elements(S2)).

zip_raises_like_lists_requires(S1, S2) -> is_valid(S1) andalso is_valid(S2).
zip_raises_like_lists_ensures(S1, S2) ->
    (try skew_list:zip(S1, S2) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:zip(elements(S1), elements(S2)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

zip_preserves_valid_requires(S1, S2) ->
    is_valid(S1) andalso is_valid(S2) andalso skew_list:length(S1) =:= skew_list:length(S2).
zip_preserves_valid_ensures(S1, S2) -> is_valid(skew_list:zip(S1, S2)).

unzip_matches_lists_requires(S) -> is_valid(S) andalso all_pairs(elements(S)).
unzip_matches_lists_ensures(S) ->
    {A, B} = skew_list:unzip(S),
    {elements(A), elements(B)} =:= lists:unzip(elements(S)).

unzip_raises_like_lists_requires(S) -> is_valid(S).
unzip_raises_like_lists_ensures(S) ->
    (try skew_list:unzip(S) of
        {A, B} -> {ok, {elements(A), elements(B)}}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:unzip(elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

unzip_preserves_valid_requires(S) -> is_valid(S) andalso all_pairs(elements(S)).
unzip_preserves_valid_ensures(S) ->
    {A, B} = skew_list:unzip(S),
    is_valid(A) andalso is_valid(B).

mapfoldl_matches_lists_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldl_returns(F, Acc, elements(S)).
mapfoldl_matches_lists_ensures(F, Acc, S) ->
    {T, A} = skew_list:mapfoldl(F, Acc, S),
    {elements(T), A} =:= lists:mapfoldl(F, Acc, elements(S)).

mapfoldl_raises_like_lists_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldl_finishes(F, Acc, elements(S)).
mapfoldl_raises_like_lists_ensures(F, Acc, S) ->
    (try skew_list:mapfoldl(F, Acc, S) of
        {T, A} -> {ok, {elements(T), A}}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:mapfoldl(F, Acc, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

mapfoldl_preserves_valid_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldl_returns(F, Acc, elements(S)).
mapfoldl_preserves_valid_ensures(F, Acc, S) ->
    {T, _A} = skew_list:mapfoldl(F, Acc, S),
    is_valid(T).

mapfoldr_matches_lists_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldr_returns(F, Acc, elements(S)).
mapfoldr_matches_lists_ensures(F, Acc, S) ->
    {T, A} = skew_list:mapfoldr(F, Acc, S),
    {elements(T), A} =:= lists:mapfoldr(F, Acc, elements(S)).

mapfoldr_raises_like_lists_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldr_finishes(F, Acc, elements(S)).
mapfoldr_raises_like_lists_ensures(F, Acc, S) ->
    (try skew_list:mapfoldr(F, Acc, S) of
        {T, A} -> {ok, {elements(T), A}}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:mapfoldr(F, Acc, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

mapfoldr_preserves_valid_requires(F, Acc, S) ->
    is_valid(S) andalso mapfoldr_returns(F, Acc, elements(S)).
mapfoldr_preserves_valid_ensures(F, Acc, S) ->
    {T, _A} = skew_list:mapfoldr(F, Acc, S),
    is_valid(T).

obs_samples_reachable_ensures() -> erlang:length(samples()) =:= 9.

equal_iff_elements_equal_requires(S1, S2) -> is_valid(S1) andalso is_valid(S2).
equal_iff_elements_equal_ensures(S1, S2) -> (S1 =:= S2) =:= (elements(S1) =:= elements(S2)).

obs_hd_cons_requires(_X, S) -> is_valid(S).
obs_hd_cons_ensures(X, S) -> skew_list:hd(skew_list:cons(X, S)) =:= X.

obs_tl_cons_requires(_X, S) -> is_valid(S).
obs_tl_cons_ensures(X, S) -> skew_list:tl(skew_list:cons(X, S)) =:= S.

obs_length_cons_requires(_X, S) -> is_valid(S).
obs_length_cons_ensures(X, S) -> skew_list:length(skew_list:cons(X, S)) =:= skew_list:length(S) + 1.

nth_matches_lists_requires(N, S) -> valid_in_range(N, S).
nth_matches_lists_ensures(N, S) -> skew_list:nth(N, S) =:= lists:nth(N, elements(S)).

nth_raises_like_lists_requires(_N, S) -> is_valid(S).
nth_raises_like_lists_ensures(N, S) ->
    (try skew_list:nth(N, S) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:nth(N, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

update_matches_ref_update_requires(N, _X, S) -> valid_in_range(N, S).
update_matches_ref_update_ensures(N, X, S) ->
    elements(skew_list:update(N, X, S)) =:= ref_update(N, X, elements(S)).

update_raises_like_ref_update_requires(_N, _X, S) -> is_valid(S).
update_raises_like_ref_update_ensures(N, X, S) ->
    (try skew_list:update(N, X, S) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try ref_update(N, X, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

update_preserves_valid_requires(N, _X, S) -> valid_in_range(N, S).
update_preserves_valid_ensures(N, X, S) -> is_valid(skew_list:update(N, X, S)).

obs_nth_1_is_hd_requires(S) -> is_valid(S) andalso skew_list:length(S) > 0.
obs_nth_1_is_hd_ensures(S) -> skew_list:nth(1, S) =:= skew_list:hd(S).

nthtail_matches_lists_requires(N, S) -> valid_in_range0(N, S).
nthtail_matches_lists_ensures(N, S) ->
    elements(skew_list:nthtail(N, S)) =:= lists:nthtail(N, elements(S)).

nthtail_raises_like_lists_requires(_N, S) -> is_valid(S).
nthtail_raises_like_lists_ensures(N, S) ->
    (try skew_list:nthtail(N, S) of
        V -> {ok, elements(V)}
    catch
        C:R -> {C, R}
    end) =:=
        (try lists:nthtail(N, elements(S)) of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end).

nthtail_preserves_valid_requires(N, S) -> valid_in_range0(N, S).
nthtail_preserves_valid_ensures(N, S) -> is_valid(skew_list:nthtail(N, S)).

-doc """
Oracle helper: whether `lists:foldl/3` returns on this input. Running out
of Lynx depth escapes the `try`, so a law using it claims nothing then.
""".
foldl_returns(F, Acc, L) ->
    try lists:foldl(F, Acc, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:foldl/3` returns or raises on this input.".
foldl_finishes(F, Acc, L) ->
    try lists:foldl(F, Acc, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:foldr/3` returns on this input.".
foldr_returns(F, Acc, L) ->
    try lists:foldr(F, Acc, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:foldr/3` returns or raises on this input.".
foldr_finishes(F, Acc, L) ->
    try lists:foldr(F, Acc, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:map/2` returns on this input.".
map_returns(F, L) ->
    try lists:map(F, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:map/2` returns or raises on this input.".
map_finishes(F, L) ->
    try lists:map(F, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:filter/2` returns on this input.".
filter_returns(F, L) ->
    try lists:filter(F, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:filter/2` returns or raises on this input.".
filter_finishes(F, L) ->
    try lists:filter(F, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:all/2` returns on this input.".
all_returns(F, L) ->
    try lists:all(F, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:all/2` returns or raises on this input.".
all_finishes(F, L) ->
    try lists:all(F, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:any/2` returns on this input.".
any_returns(F, L) ->
    try lists:any(F, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:any/2` returns or raises on this input.".
any_finishes(F, L) ->
    try lists:any(F, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:mapfoldl/3` returns on this input.".
mapfoldl_returns(F, Acc, L) ->
    try lists:mapfoldl(F, Acc, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:mapfoldl/3` returns or raises on this input.".
mapfoldl_finishes(F, Acc, L) ->
    try lists:mapfoldl(F, Acc, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc "Oracle helper: whether `lists:mapfoldr/3` returns on this input.".
mapfoldr_returns(F, Acc, L) ->
    try lists:mapfoldr(F, Acc, L) of
        _ -> true
    catch
        _:_ -> false
    end.

-doc "Oracle helper: whether `lists:mapfoldr/3` returns or raises on this input.".
mapfoldr_finishes(F, Acc, L) ->
    try lists:mapfoldr(F, Acc, L) of
        _ -> true
    catch
        _:_ -> true
    end.

-doc """
The sample funs. Reaching this from a law puts them in Lynx's fun table, so
the higher-order laws range over real funs. All are pure.
""".
samples() ->
    [
        fun sample_id/1,
        fun sample_raise/1,
        fun sample_throw/1,
        fun sample_maybe/1,
        fun sample_add/2,
        fun sample_raise2/2,
        fun sample_throw2/2,
        fun sample_exit2/2,
        fun sample_pair2/2
    ].

sample_id(X) -> X.
sample_raise(X) -> erlang:error({sample, X}).
sample_throw(X) -> throw({sample, X}).
sample_maybe(_X) -> 'maybe'.
sample_add(X, Acc) -> {X, Acc}.
sample_raise2(X, _Acc) -> erlang:error({sample, X}).
sample_throw2(X, _Acc) -> throw({sample, X}).
sample_exit2(X, _Acc) -> exit({sample, X}).
sample_pair2(X, Acc) -> {X, [X | Acc]}.

%% Trusted helpers. A maintainer reviews these before laws use them.

-doc "Whether every element of the plain list `L` is a 2-tuple.".
all_pairs([]) -> true;
all_pairs([{_, _} | Rest]) -> all_pairs(Rest);
all_pairs([_ | _]) -> false.

-doc "The elements of a skew list in order: the reference every results law compares against.".
elements({skew_list, _Len, Trees}) -> elements_spine(Trees, []).

elements_spine([], Acc) -> Acc;
elements_spine([{W, T} | Rest], Acc) -> elements_tree(W, T, elements_spine(Rest, Acc)).

elements_tree(1, X, Acc) ->
    [X | Acc];
elements_tree(W, {X, L, R}, Acc) ->
    Half = W div 2,
    [X | elements_tree(Half, L, elements_tree(Half, R, Acc))].

-doc """
Validity V1-V3: every size is 2^k - 1 and matches its tree; sizes strictly
increase except that the first two may be equal; Len is the sum of sizes.
""".
is_valid({skew_list, Len, Trees}) when is_integer(Len), Len >= 0 ->
    spine_ok(Trees) andalso sum_sizes(Trees) =:= Len;
is_valid(_) ->
    false.

spine_ok([]) ->
    true;
spine_ok([{W, T}]) ->
    tree_ok(W, T);
spine_ok([{W1, T1}, {W2, T2} | Rest]) ->
    tree_ok(W1, T1) andalso is_integer(W2) andalso W1 =< W2 andalso ascending([{W2, T2} | Rest]);
spine_ok(_) ->
    false.

ascending([{W, T}]) ->
    tree_ok(W, T);
ascending([{W1, T1}, {W2, T2} | Rest]) ->
    tree_ok(W1, T1) andalso is_integer(W2) andalso W1 < W2 andalso ascending([{W2, T2} | Rest]);
ascending(_) ->
    false.

tree_ok(1, _X) ->
    true;
tree_ok(W, {_X, L, R}) when is_integer(W), W >= 3, W rem 2 =:= 1 ->
    tree_ok(W div 2, L) andalso tree_ok(W div 2, R);
tree_ok(_, _) ->
    false.

sum_sizes([]) -> 0;
sum_sizes([{W, _} | Rest]) -> W + sum_sizes(Rest).

-doc "True for a proper list.".
is_proper([]) -> true;
is_proper([_ | T]) -> is_proper(T);
is_proper(_) -> false.

-doc "Valid skew list with an integer position inside it.".
valid_in_range(N, S) ->
    is_valid(S) andalso is_integer(N) andalso N >= 1 andalso N =< skew_list:length(S).

-doc """
Trusted reference for `skew_list:update/3`: raises what `lists:nth(N, L)`
raises, otherwise replaces position `N` of `L` with `X`.
""".
ref_update(N, X, L) ->
    _ = lists:nth(N, L),
    rep(N, X, L).

rep(1, X, [_ | T]) -> [X | T];
rep(N, X, [H | T]) -> [H | rep(N - 1, X, T)].

-doc "Valid skew list with an integer count between 0 and its length.".
valid_in_range0(N, S) ->
    is_valid(S) andalso is_integer(N) andalso N >= 0 andalso N =< skew_list:length(S).
