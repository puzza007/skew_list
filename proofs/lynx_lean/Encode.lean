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

/-- `xs` consed onto `acc`. -/
def encodeListOnto : List Lynx.Term → Lynx.Term → Lynx.Term
  | [], acc => acc
  | x :: xs, acc => .cons x (encodeListOnto xs acc)

def encodeList (xs : List Lynx.Term) : Lynx.Term := encodeListOnto xs .nil

theorem encodeListOnto_append (xs ys : List Lynx.Term) (acc : Lynx.Term) :
    encodeListOnto (xs ++ ys) acc = encodeListOnto xs (encodeListOnto ys acc) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeListOnto, ih]

def encodeError : SkewError → Lynx.Exception
  | .functionClause => .error (.atom "function_clause")
  | .badarg => .error (.atom "badarg")

theorem encode_new : encode SkewList.new = .tuple #[.atom "skew_list", .integer 0, .nil] := rfl

end SkewProofs
