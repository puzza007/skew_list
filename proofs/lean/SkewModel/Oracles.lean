module

public import SkewModel.Errors

@[expose] public section

namespace SkewModel

/-! Monadic `List` oracles, 1-based like `lists`. Each raises the error the
pinned OTP raises (docs/designs/skew_list_spike.md). -/

def List.hdE {α : Type} : List α → Except SkewError α
  | x :: _ => .ok x
  | [] => .error .badarg

def List.tlE {α : Type} : List α → Except SkewError (List α)
  | _ :: xs => .ok xs
  | [] => .error .badarg

def List.nthE {α : Type} : Int → List α → Except SkewError α
  | 1, x :: _ => .ok x
  | n, _ :: xs => if n > 1 then List.nthE (n - 1) xs else .error .functionClause
  | _, [] => .error .functionClause

end SkewModel
