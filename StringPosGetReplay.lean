theorem string_pos_ascii : ("abc".pos ⟨1⟩ (by decide)).get (by decide) = 'b' := rfl
theorem string_pos_two_byte : ("aé𝄞z".pos ⟨1⟩ (by decide)).get (by decide) = 'é' := rfl
theorem string_pos_four_byte : ("aé𝄞z".pos ⟨3⟩ (by decide)).get (by decide) = '𝄞' := rfl
theorem string_pos_after_four_byte : ("aé𝄞z".pos ⟨7⟩ (by decide)).get (by decide) = 'z' := rfl
