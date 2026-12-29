theorem check00 : (BitVec.intMin 0).toNat = 0 := by decide
theorem check01 : (BitVec.intMax 4).toNat = 7 := by decide
theorem check02 : (BitVec.twoPow 4 4).toNat = 0 := by decide
theorem check03 : (BitVec.ofBool true).toNat = 1 := by decide
theorem check04 : (BitVec.ofNatClamp 4 19).toNat = 15 := by decide
theorem check05 : (BitVec.fill 4 true).toNat = 15 := by decide
theorem check06 : (BitVec.cons true 3#4).toNat = 19 := by decide
theorem check07 : (BitVec.concat 3#4 true).toNat = 7 := by decide
theorem check08 : (BitVec.shiftConcat 9#4 true).toNat = 3 := by decide
theorem check09 : (BitVec.extractLsb 3 1 13#4).toNat = 6 := by decide
theorem check10 : (BitVec.sshiftRight' 12#4 1#2).toNat = 14 := by decide
theorem check11 : (BitVec.ofNatLT (w := 4) 5 (by decide)).toNat = 5 := by decide
theorem check12 : (BitVec.truncate 2 7#4).toNat = 3 := by decide
theorem check13 : BitVec.negOverflow 8#4 = true := by decide
theorem check14 : BitVec.uaddOverflow 15#4 1#4 = true := by decide
theorem check15 : BitVec.usubOverflow 0#4 1#4 = true := by decide
theorem check16 : BitVec.umulOverflow 8#4 2#4 = true := by decide
theorem check17 : BitVec.saddOverflow 7#4 1#4 = true := by decide
theorem check18 : BitVec.ssubOverflow 8#4 1#4 = true := by decide
theorem check19 : BitVec.smulOverflow 12#4 3#4 = true := by decide
theorem check20 : BitVec.smulOverflow 12#4 2#4 = false := by decide
theorem check21 : BitVec.negOverflow 0#0 = false := by decide
theorem check22 : (13#4).reverse.toNat = 11 := by decide
theorem check23 (n : Nat) (x : Fin n) (k : Nat) : (x^k).val = x.val^k % n := Fin.val_pow x k
theorem check24 (w : Nat) (x : BitVec w) (k : Nat) : (x^k).toNat = x.toNat^k % 2^w := BitVec.toNat_pow x k
theorem check25 : (0#0 ^ (0 : Nat)).toNat = 0 := by decide
theorem check26 : ((4 : Fin 5) ^ (3 : Nat)).val = 4 := by decide
theorem check27 : (5#3 ^ (3 : Nat)).toNat = 5 := by decide
