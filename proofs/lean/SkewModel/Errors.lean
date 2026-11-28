module

@[expose] public section

namespace SkewModel

/-- The value-dependent errors the Tier 1 operations raise (see
docs/designs/skew_list_spike.md). Encode.lean maps them to Lynx exceptions. -/
inductive SkewError where
  | functionClause
  | badarg
  deriving DecidableEq

end SkewModel
