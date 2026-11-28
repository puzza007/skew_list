module

public import Lynx

@[expose] public section

namespace SkewProofs

open SkewModel

/-- Erlang encoding of a tree of size `w`: a size-1 tree is the bare element,
a larger tree is `{X, Left, Right}`. -/
def encodeTree : Tree Lynx.Term → Lynx.Term
  | .leaf x => x
  | .node x l r => .tuple #[x, encodeTree l, encodeTree r]

def encodeSpine : List (Nat × Tree Lynx.Term) → Lynx.Term
  | [] => .nil
  | (w, t) :: rest => .cons (.tuple #[.integer w, encodeTree t]) (encodeSpine rest)

/-- `{skew_list, Len, Trees}`. -/
def encode (s : SkewList Lynx.Term) : Lynx.Term :=
  .tuple #[.atom "skew_list", .integer s.len, encodeSpine s.trees]

def encodeList : List Lynx.Term → Lynx.Term
  | [] => .nil
  | x :: xs => .cons x (encodeList xs)

def encodeError : SkewError → Lynx.Exception
  | .functionClause => .error (.atom "function_clause")
  | .badarg => .error (.atom "badarg")

theorem encode_new : encode SkewList.new = .tuple #[.atom "skew_list", .integer 0, .nil] := rfl

end SkewProofs
