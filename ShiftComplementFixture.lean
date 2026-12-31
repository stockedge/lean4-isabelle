import Std.Tactic

abbrev BitVec.unsigned {w} (x : BitVec w) : Int := Int.ofNat x.toNat
abbrev BitVec.signed {w} (x : BitVec w) := x.toInt

theorem bv_natcast {w : Nat} (n : Nat) : (n : BitVec w).toNat = n % 2 ^ w := by simp
theorem bv_mask_subtract : ((BitVec.ofNat 16 (2 ^ 8) - 1)).unsigned = 2 ^ 8 - 1 := by grind
theorem bv_pow_unsigned (x : BitVec 16) (n : Nat) : (x.pow n).unsigned = (x.unsigned ^ n) % 2 ^ 16 := by grind
theorem bv_pow_signed (x : BitVec 16) (n : Nat) : (x.pow n).signed = (x.signed ^ n).bmod (2 ^ 16) := by grind
theorem bv_shift_right_signed (x : BitVec 16) (n : Nat) : (x.sshiftRight n).signed = x.signed >>> n := by grind
theorem bv_complement_signed (x : BitVec 16) : (~~~x).signed = (~~~x.signed).bmod (2 ^ 16) := by grind
theorem bv_complement_value (x : BitVec 16) : (~~~x).signed = -x.signed - 1 := by grind
theorem bv_complement_sum (x y : BitVec 16) : (~~~(x + y)).signed = (~~~(x.signed + y.signed)).bmod (2 ^ 16) := by grind
theorem bv_shift_left_signed (x : BitVec 16) (n : Nat) : (x <<< n).signed = (x.signed <<< n).bmod (2 ^ 16) := by grind
theorem bv_shift_left_nested (x : BitVec 16) (m n : Nat) : ((x <<< m) <<< n).signed = (x.signed * 2 ^ m * 2 ^ n).bmod (2 ^ 16) := by grind
theorem bv_shift_left_one (x : BitVec 16) : (x <<< 1).signed = (x.signed <<< 1).bmod (2 ^ 16) := by grind

theorem int_shift_right_floor (x : Int) (n : Nat) : x >>> n = x / (2 ^ n : Int) := by simp [Int.shiftRight_eq_div_pow]
theorem int_shift_left (x : Int) (n : Nat) : x <<< n = x * (2 ^ n : Int) := by simp [Int.shiftLeft_eq]
theorem int_complement (x : Int) : ~~~x = -x - 1 := Int.not_eq_neg_sub_one x

#guard ((-7 : Int) >>> 1) == -4
#guard !((( -7 : Int) >>> 1) == -3)
#guard (~~~(0 : Int)) == -1
#guard !((~~~(0 : Int)) == 0)
#guard ((256 : BitVec 8).toNat) == 0
#guard !(((256 : BitVec 8).toNat) == 256)

theorem bv_toInt_add {w : Nat} (x y : BitVec w) :
    (x + y).toInt = (x.toInt + y.toInt).bmod (2 ^ w) := by
  simp [BitVec.toInt_eq_toNat_bmod, -Int.natCast_pow]

theorem bv_toInt_ofNat {w : Nat} (x : Nat) :
    (BitVec.ofNat w x).toInt = (x : Int).bmod (2 ^ w) := by
  simp [BitVec.toInt_eq_toNat_bmod, -Int.natCast_pow]

theorem bv_msb_eq_toInt {w : Nat} (x : BitVec w) :
    x.msb = decide (x.toInt < 0) := by
  by_cases h : x.msb <;> simp [h, BitVec.toInt_eq_msb_cond, -Int.natCast_pow] <;> omega
