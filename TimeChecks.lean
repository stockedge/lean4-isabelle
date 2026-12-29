import Std.Time
open Std.Time

-- OfNat wraps before the leap-second carrier is widened.
theorem leapLiteral : (60 : Second.Ordinal true).toNat = 0 := rfl
theorem leapExplicit : (Second.Ordinal.ofInt (leap := true) 60 (by decide)).toInt = 60 := rfl
theorem wrapsDay : (0 : Day.Ordinal).toNat = 31 := rfl
theorem negativeOffset : (-2 : Minute.Offset) + (1 : Second.Offset) = (-119 : Second.Offset) := rfl
