import Std.Tactic.BVDecide

theorem toInt_allOnes (w : Nat) : (BitVec.allOnes w).toInt = if 0 < w then -1 else 0 := by
  by_cases h : w = 0
  · grind
  · have : 1 < 2 ^ w := by simp [h]
    grind [BitVec.toInt]

theorem getLsbD_ofNat (n x i : Nat) :
    BitVec.getLsbD (BitVec.ofNat n x) i = (decide (i < n) && x.testBit i) := by
  simp [BitVec.getLsbD, BitVec.ofNat, Fin.val_ofNat]
