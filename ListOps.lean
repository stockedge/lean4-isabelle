theorem list00 : [1,2,3].countP (fun x => x < 3) = 2 := by decide
theorem list01 : [1,2,3].filter (fun x => x < 3) = [1,2] := by decide
theorem list02 : [1,2,3].filterMap (fun x => if x = 2 then none else some x) = [1,3] := by decide
theorem list03 : [1,2].flatMap (fun x => [x,0]) = [1,0,2,0] := by decide
theorem list04 : [[1,2],[],[3]].flatten = [1,2,3] := by decide
theorem list05 : [1,2,3].foldl (fun a x => a * 10 + x) 0 = 123 := by decide
theorem list06 : [1,2,3].foldr (fun x a => a * 10 + x) 0 = 321 := by decide
theorem list07 : [1,2].all (fun x => x < 3) = true := by decide
theorem list08 : [1,2].any (fun x => x = 3) = false := by decide
theorem list09 : [1,2,1].count 1 = 2 := by decide
theorem list10 : [1,2,3].set 1 4 = [1,4,3] := by decide
theorem list11 : [1,2].set 3 4 = [1,2] := by decide
theorem list12 : [1,2].findIdx (fun x => x = 3) = 2 := by decide
theorem list13 : [1,2].head (by decide) = 1 := by decide
theorem list14 : [1,2].getLast (by decide) = 2 := by decide
theorem list15 : [1,2].head? = some 1 := by decide
theorem list16 : [1,2].getLast? = some 2 := by decide
theorem list17 : [1,2].tail = [2] := by decide
theorem list18 : [1,2].dropLast = [1] := by decide
theorem list19 : ([] : List Nat).head? = none := by decide
theorem list20 : ([] : List Nat).getLast? = none := by decide
theorem list21 : ([1,2] : List Nat).isEmpty = false := by decide
theorem list22 : ([] : List Nat).tail? = none := by decide
theorem list23 : [1,2].tail? = some [2] := by decide
theorem list24 : ([] : List Nat).headD 7 = 7 := by decide
theorem list25 : [1,2].tailD [7] = [2] := by decide
theorem list26 : [1,2].getLastD 7 = 2 := by decide
theorem list27 : (none : Option Nat).getD 7 = 7 := by decide
theorem list28 : [1,2].take 3 = [1,2] := by decide
theorem list29 : [1,2].drop 1 = [2] := by decide
theorem list30 : [1,2].getD 2 7 = 7 := by decide
theorem list31 : [1,2].getD 1 7 = 2 := by decide
theorem list32 : [1,2].zip [3] = [(1,3)] := by decide
theorem list33 : [1,2,3].partition (fun x => x < 3) = ([1,2],[3]) := by decide
theorem list34 : [1,2].contains 2 = true := by decide
theorem list35 : List.elem 3 [1,2] = false := by decide
theorem list36 : @List.contains Nat ⟨fun x y => decide (x < y)⟩ [3] 2 = true := by decide
theorem list37 : @List.elem Nat ⟨fun x y => decide (x < y)⟩ 3 [2] = false := by decide
theorem list38 [BEq Nat] (a b : Nat) : [a].contains b = (b == a) := by cases h : (b == a) <;> simp [List.contains, List.elem, h]
theorem list39 [BEq Nat] (a b : Nat) : ([a] == [b]) = (a == b) := by simp
theorem list40 : [1,2].map ((fun x : Nat => x + 3) ∘ (fun x => x * 2)) = [5,7] := by decide
theorem list41 (f g : Nat → Nat) (x : Nat) : (f ∘ g) x = f (g x) := by rfl
theorem list42 : (#[1,2].set 1 7).toList = [1,7] := by decide
theorem list43 : (#[1,2].set! 1 7).toList = [1,7] := by decide
theorem list44 : (#[1,2].set! 2 7).toList = [1,2] := by decide
theorem list45 : [2,3,4].sum = 9 := by decide
theorem list46 : List.insert 1 [2,1] = [2,1] := by decide
theorem list47 : List.insert 3 [2,1] = [3,2,1] := by decide
theorem list48 : (some 4).isSome = true := by decide
theorem list49 : (none : Option Nat).isNone = true := by decide
theorem list50 : (some 5).toList = [5] := by decide
theorem list51 : (none : Option Nat).toArray.toList = [] := by decide
theorem list52 : (some 6).get (by decide) = 6 := by decide
theorem list53 : (some 4).or (some 5) = some 4 := by decide
theorem list54 : (none : Option Nat).or (some 5) = some 5 := by decide
theorem list55 : Option.all (fun x => x < 2) (none : Option Nat) = true := by decide
theorem list56 : Option.any (fun x => x < 2) (some 3) = false := by decide
theorem list57 : Option.map (fun x => x + 2) (some 3) = some 5 := by decide
theorem list58 : [1,2].map id = [1,2] := by decide
theorem list59 : [1,2].filterMap some = [1,2] := by decide
theorem list60 : [1,2].foldr List.cons [3] = [1,2,3] := by decide
theorem list61 : [[1,2],[3]].map List.reverse = [[2,1],[3]] := by decide
theorem list62 : [[1,2],[3]].map List.length = [2,1] := by decide
theorem list63 : [[1,2]].map (List.map (fun x => x + 1)) = [[2,3]] := by decide
theorem list64 : [1,2].get ⟨1, by decide⟩ = 2 := by decide
theorem list65 : List.reverseAux [1,2] [3] = [2,1,3] := by decide
theorem list66 : Option.bind (some 4) (fun x => some (x+1)) = some 5 := by decide
theorem list67 : 3 ∈ some 3 := by decide
theorem list68 : [none, some 3, some 4].findSome? id = some 3 := by decide
theorem list69 : [[[1],[2]]].map List.flatten = [[1,2]] := by decide
theorem list70 : List.zipWith (fun n b => (b,n)) [1,2,3] [true,false] = [(true,1),(false,2)] := by decide
theorem list71 : List.zipWith (fun n m => n - m) [9,2] [5,4,8] = [4,0] := by decide
