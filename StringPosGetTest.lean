import Bridge

open Bridge

-- Character positions are byte offsets, but the HOL value model is a list of
-- Unicode scalar values. Only offsets at character starts are accepted.
example : literalStringCharAtByteOffset? "aé𝄞z" 0 = some 97 := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 1 = some 233 := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 3 = some 119070 := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 7 = some 122 := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 2 = none := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 4 = none := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 8 = none := rfl
example : literalStringCharAtByteOffset? "aé𝄞z" 99 = none := rfl

-- The emitted code point agrees with the character-list model at a UTF-8
-- boundary, and Lean's own String.Pos.get reduces to the same character.
example : literalStringCharAtByteOffset? "aé𝄞z" 3 = some (Char.toNat '𝄞') := rfl
example : ("abc".pos ⟨1⟩ (by decide_cbv)).get (by decide_cbv) = 'b' := rfl
example : ("aé𝄞z".pos ⟨3⟩ (by decide_cbv)).get (by decide_cbv) = '𝄞' := rfl
