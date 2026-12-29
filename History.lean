def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n
theorem fibTest : fib 3 = 2 := rfl

def weighted (seed : Nat) : Nat → Nat
  | 0 => seed
  | 1 => 2
  | 2 => 3
  | n+3 => weighted seed (n+2) + 10 * weighted seed (n+1) + 100 * weighted seed n
theorem weightedTest (seed : Nat) : weighted seed 3 = 3 + 10 * 2 + 100 * seed := rfl
