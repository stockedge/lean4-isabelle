import Std.Tactic

theorem nat_mask_slice (x : Nat) : x &&& 16 = x / 16 % 2 * 16 := by grind

theorem nat_mask_slice_swapped (x : Nat) : 0xe0 &&& x = x / 32 % 8 * 32 := by grind

theorem nat_mask_le (x : Nat) : x &&& 0xe0 ≤ x := by grind

theorem nat_mask_mod_zero (x : Nat) : (x &&& 0xe0) % 32 = 0 := by grind

theorem nat_mask_large (x : Nat) : x &&& 0xffffffff00000000 = x / 2^32 % 2^32 * 2^32 := by grind
