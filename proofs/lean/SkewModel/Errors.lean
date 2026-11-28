module

@[expose] public section

namespace SkewModel

/-- The value-dependent errors the Tier 1 operations raise, as observed on the
pinned OTP release. Encode.lean maps them to Lynx exceptions. -/
inductive SkewError where
  | functionClause
  | badarg
  deriving DecidableEq

end SkewModel
