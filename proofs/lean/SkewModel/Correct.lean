module

public import SkewModel.Ops

@[expose] public section

namespace SkewModel

namespace SkewList

theorem new_valid {α : Type} : (new : SkewList α).Valid := by
  simp [new, Valid, SpineOk]

theorem new_correct {α : Type} : (new : SkewList α).toList = [] := rfl

end SkewList

end SkewModel
