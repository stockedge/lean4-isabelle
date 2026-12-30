theorem nat_shiftl_huge_mul_zero : (0 : Nat) <<< 1000000 = 0 := by rfl

theorem nat_shiftl_nested_mul_zero : (0 : Nat) <<< (2 ^ 100) = 0 := by rfl

theorem nat_bitwise_nested_div_zero : (0 : Nat) >>> (2 ^ 20) = 0 := by rfl

theorem nat_bitwise_nested_mul_zero : (0 : Nat) <<< (2 ^ 20) = 0 := by rfl

theorem nat_shiftl_small_zero : (0 : Nat) <<< 0 = 0 := by rfl
