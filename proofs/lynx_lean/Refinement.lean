namespace SkewProofs

/-! Refinement lemmas: each translated `Erlang.skew_list` export on encoded
arguments equals the encoded model result. Added per phase. -/

theorem new_refines : Erlang.skew_list.«new/0» = .ok (encode SkewModel.SkewList.new) := rfl

end SkewProofs
