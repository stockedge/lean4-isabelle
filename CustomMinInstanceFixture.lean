def customFirstMin : Min UInt8 where
  min _ _ := 0

theorem custom_min_instance_commutative (a b : UInt8) :
    @Min.min UInt8 customFirstMin a b = @Min.min UInt8 customFirstMin b a := by
  rfl
