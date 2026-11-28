module

public import SkewModel.Valid

@[expose] public section

namespace SkewModel

/-! ## `nth` and `update` -/

def List.updateE {α : Type} (n : Int) (x : α) (xs : List α) : Except SkewError (List α) :=
  match List.nthE n xs with
  | .error e => .error e
  | .ok _ => .ok (xs.set (n - 1).toNat x)

theorem List.nthE_spec {α : Type} : ∀ (n : Int) (xs : List α),
    List.nthE n xs = if 1 ≤ n then
      (match xs[(n - 1).toNat]? with | some x => .ok x | none => .error .functionClause)
    else .error .functionClause
  | n, [] => by simp [List.nthE]
  | n, x :: xs => by
    have ih := List.nthE_spec (n - 1) xs
    by_cases h1 : n = 1
    · subst h1; rfl
    · have e : List.nthE n (x :: xs) = if n > 1 then List.nthE (n - 1) xs else .error .functionClause := by
        rw [List.nthE.eq_def]
        split
        · rename_i heq; simp at heq; omega
        · rename_i heq; cases heq; rfl
        · rename_i heq; simp at heq
      rw [e, ih]
      by_cases h2 : n > 1
      · have hx : (n - 1).toNat = (n - 1 - 1).toNat + 1 := by omega
        simp only [h2, ite_true, show (1 : Int) ≤ n - 1 by omega, show (1 : Int) ≤ n by omega, hx,
          List.getElem?_cons_succ]
      · simp only [h2, ite_false, show ¬ (1 : Int) ≤ n by omega]

theorem List.nthE_nil {α : Type} (n : Int) : List.nthE n ([] : List α) = .error .functionClause := by
  simp [List.nthE]

theorem List.nthE_one {α : Type} (x : α) (xs : List α) : List.nthE 1 (x :: xs) = .ok x := rfl

theorem List.nthE_succ {α : Type} (n : Int) (x : α) (xs : List α) (h : n > 1) :
    List.nthE n (x :: xs) = List.nthE (n - 1) xs := by
  rw [List.nthE.eq_def]
  split
  · rename_i heq; simp at heq; omega
  · rename_i heq; cases heq; simp [h]
  · rename_i heq; simp at heq

theorem List.nthE_lt_one {α : Type} (n : Int) (xs : List α) (h : n < 1) :
    List.nthE n xs = .error .functionClause := by
  rw [List.nthE_spec]; simp [show ¬ (1 : Int) ≤ n by omega]

namespace Tree

def nthTree {α : Type} : Nat → Nat → Tree α → Option α
  | _, 0, .leaf x => some x
  | _, _ + 1, .leaf _ => none
  | _, 0, .node x _ _ => some x
  | w, i + 1, .node _ l r => if i < w / 2 then nthTree (w / 2) i l else nthTree (w / 2) (i - w / 2) r

theorem nthTree_eq {α : Type} : ∀ (w i : Nat) (t : Tree α), t.Shaped w → nthTree w i t = t.toList[i]?
  | _, 0, .leaf _, _ => rfl
  | _, _ + 1, .leaf _, _ => rfl
  | _, 0, .node _ _ _, _ => rfl
  | w, i + 1, .node x l r, h => by
    rw [shaped_node] at h
    obtain ⟨_, _, hl, hr⟩ := h
    have hlen := shaped_length hl
    simp only [nthTree, toList, List.getElem?_cons_succ]
    rw [List.getElem?_append]
    split
    · rename_i hi; rw [nthTree_eq _ _ _ hl, ite_eq_left (by omega)]
    · rename_i hi; rw [nthTree_eq _ _ _ hr, ite_eq_right (by omega), hlen]

def updateTree {α : Type} : Nat → Nat → α → Tree α → Tree α
  | _, 0, x, .leaf _ => .leaf x
  | _, _ + 1, _, .leaf y => .leaf y
  | _, 0, x, .node _ l r => .node x l r
  | w, i + 1, x, .node y l r =>
    if i < w / 2 then .node y (updateTree (w / 2) i x l) r else .node y l (updateTree (w / 2) (i - w / 2) x r)

theorem updateTree_spec {α : Type} : ∀ (w i : Nat) (x : α) (t : Tree α), t.Shaped w →
    (updateTree w i x t).Shaped w ∧ (updateTree w i x t).toList = t.toList.set i x
  | _, 0, _, .leaf _, h => ⟨by simp only [updateTree]; rw [shaped_leaf] at h ⊢; exact h, rfl⟩
  | _, _ + 1, _, .leaf _, h => ⟨h, by simp [updateTree, toList]⟩
  | _, 0, _, .node _ _ _, h => ⟨by simp only [updateTree]; rw [shaped_node] at h ⊢; exact h, rfl⟩
  | w, i + 1, x, .node y l r, h => by
    have h' := h
    rw [shaped_node] at h'
    obtain ⟨h3, hodd, hl, hr⟩ := h'
    have hlen := shaped_length hl
    simp only [updateTree]
    split
    · rename_i hi
      obtain ⟨sl, tl⟩ := updateTree_spec (w / 2) i x l hl
      refine ⟨by rw [shaped_node]; exact ⟨h3, hodd, sl, hr⟩, ?_⟩
      simp only [toList, List.set_cons_succ, tl]
      rw [List.set_append_left _ _ (by omega)]
    · rename_i hi
      obtain ⟨sr, tr⟩ := updateTree_spec (w / 2) (i - w / 2) x r hr
      refine ⟨by rw [shaped_node]; exact ⟨h3, hodd, hl, sr⟩, ?_⟩
      simp only [toList, List.set_cons_succ, tr]
      rw [List.set_append_right _ _ (by omega), hlen]

end Tree

namespace SkewList

open Tree

def nthTrees {α : Type} : Nat → List (Nat × Tree α) → Option α
  | _, [] => none
  | i, (w, t) :: rest => if i < w then nthTree w i t else nthTrees (i - w) rest

theorem nthTrees_eq {α : Type} : ∀ (i : Nat) (ts : List (Nat × Tree α)), (∀ p ∈ ts, p.2.Shaped p.1) →
    nthTrees i ts = (ts.flatMap (fun p => p.2.toList))[i]?
  | _, [], _ => rfl
  | i, (w, t) :: rest, hs => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    have hlen := shaped_length ht
    simp only [nthTrees, List.flatMap_cons]
    rw [List.getElem?_append]
    split
    · rename_i hi; rw [nthTree_eq _ _ _ ht, ite_eq_left (by omega)]
    · rename_i hi
      rw [nthTrees_eq _ _ (fun p hp => hs p (by simp [hp])), ite_eq_right (by omega), hlen]

def nth {α : Type} (n : Int) (s : SkewList α) : Except SkewError α :=
  if 1 ≤ n ∧ n ≤ s.len then
    match nthTrees (n - 1).toNat s.trees with
    | some x => .ok x
    | none => .error .functionClause
  else .error .functionClause

theorem nth_correct {α : Type} {s : SkewList α} (h : s.Valid) (n : Int) :
    s.nth n = List.nthE n s.toList := by
  rw [List.nthE_spec, nth, nthTrees_eq _ _ h.1]
  have hlen := length_correct h
  simp only [toList] at hlen ⊢
  by_cases h1 : 1 ≤ n
  · by_cases h2 : n ≤ s.len
    · simp [h1, h2]
    · have : (s.trees.flatMap (fun p => p.2.toList))[n.toNat - 1]? = none := by
        rw [List.getElem?_eq_none_iff]; omega
      simp [h1, h2, this]
  · simp [h1]

def updateTrees {α : Type} : Nat → α → List (Nat × Tree α) → List (Nat × Tree α)
  | _, _, [] => []
  | i, x, (w, t) :: rest =>
    if i < w then (w, updateTree w i x t) :: rest else (w, t) :: updateTrees (i - w) x rest

theorem updateTrees_spec {α : Type} : ∀ (i : Nat) (x : α) (ts : List (Nat × Tree α)),
    (∀ p ∈ ts, p.2.Shaped p.1) →
    (∀ p ∈ updateTrees i x ts, p.2.Shaped p.1) ∧ (updateTrees i x ts).map Prod.fst = ts.map Prod.fst ∧
      (updateTrees i x ts).flatMap (fun p => p.2.toList) = (ts.flatMap (fun p => p.2.toList)).set i x
  | _, _, [], _ => by simp [updateTrees]
  | i, x, (w, t) :: rest, hs => by
    have ht : t.Shaped w := hs (w, t) (by simp)
    have hlen := shaped_length ht
    have hrest : ∀ p ∈ rest, p.2.Shaped p.1 := fun p hp => hs p (by simp [hp])
    simp only [updateTrees]
    split
    · rename_i hi
      obtain ⟨st, tt⟩ := updateTree_spec w i x t ht
      refine ⟨?_, by simp, ?_⟩
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with hp | hp
        · rw [hp]; exact st
        · exact hrest p hp
      · simp only [List.flatMap_cons, tt]; rw [List.set_append_left _ _ (by omega)]
    · rename_i hi
      obtain ⟨s1, s2, s3⟩ := updateTrees_spec (i - w) x rest hrest
      refine ⟨?_, by simp [s2], ?_⟩
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with hp | hp
        · rw [hp]; exact ht
        · exact s1 p hp
      · simp only [List.flatMap_cons, s3]; rw [List.set_append_right _ _ (by omega), hlen]

def update {α : Type} (n : Int) (x : α) (s : SkewList α) : Except SkewError (SkewList α) :=
  if 1 ≤ n ∧ n ≤ s.len then .ok ⟨s.len, updateTrees (n - 1).toNat x s.trees⟩
  else .error .functionClause

theorem update_valid {α : Type} {s s' : SkewList α} {n : Int} {x : α} (h : s.Valid)
    (hu : s.update n x = .ok s') : s'.Valid := by
  unfold update at hu
  split at hu
  · cases hu
    obtain ⟨hs, hspine, hlen⟩ := h
    obtain ⟨s1, s2, _⟩ := updateTrees_spec (n - 1).toNat x s.trees hs
    exact ⟨s1, by rw [s2]; exact hspine, by rw [s2]; exact hlen⟩
  · cases hu

theorem update_correct {α : Type} {s : SkewList α} (h : s.Valid) (n : Int) (x : α) :
    (s.update n x).map toList = List.updateE n x s.toList := by
  have hn := nth_correct h n
  unfold List.updateE
  rw [← hn]
  unfold update nth
  by_cases hr : 1 ≤ n ∧ n ≤ s.len
  · rw [ite_eq_left hr, ite_eq_left hr]
    have hlen := length_correct h
    rw [nthTrees_eq _ _ h.1]
    have hi : (n - 1).toNat < (s.trees.flatMap (fun p => p.2.toList)).length := by
      simp only [toList] at hlen; omega
    rw [List.getElem?_eq_getElem hi]
    obtain ⟨_, _, s3⟩ := updateTrees_spec (n - 1).toNat x s.trees h.1
    simp only [Except.map, toList, s3]
  · rw [ite_eq_right hr, ite_eq_right hr]; rfl

end SkewList

end SkewModel
