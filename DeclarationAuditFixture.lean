-- Strings and comments are not declarations.
def decoy : String := "theorem inside_string : True := True.intro"
/- theorem inside_comment : True := True.intro -/

@[simp,
  reducible] theorem multiline_attribute : True := True.intro

protected noncomputable theorem modified_declaration : True := True.intro

example : True := True.intro theorem same_line_second : True := True.intro

#guard_msgs in
example : True := True.intro

#check `(command| theorem quoted_decoy : True := by trivial)
