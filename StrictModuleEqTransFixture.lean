module
@[expose] public section

theorem strict_module_eq_trans (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c :=
  Eq.trans hab hbc

namespace StrictFakePrelude

axiom trans (a b c : Nat) : a = b → b = c → a = c

end StrictFakePrelude

theorem strict_module_fake_eq_trans (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c :=
  StrictFakePrelude.trans a b c hab hbc
