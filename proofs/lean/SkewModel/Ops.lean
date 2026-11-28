module

public import SkewModel.SkewList
public import SkewModel.Errors

@[expose] public section

namespace SkewModel

namespace SkewList

def new {α : Type} : SkewList α := ⟨0, []⟩

end SkewList

end SkewModel
