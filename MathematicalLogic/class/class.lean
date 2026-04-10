-- import Mathlib
-- define the add for nat
def add : Nat → Nat → Nat
| 0, n => n
| m+1, n => add m n+1

example : add 3 2 = 5 := by rfl

def m : Nat := 1
def n : Nat := 0
def b1 : Bool := true
def b2 : Bool := false

#check m
#check b1 && b2
#eval m + 2
#eval b1 || b2

-- type work as object
#check Nat

#check Nat → Bool
#check Nat × Bool

#check Nat × Nat → Nat
#check Nat → (Nat → Nat)
#check (Nat → Nat) → Nat

-- abstract and calc of function
-- λ and fun are synonym
#check fun (x : Nat) => x + 5
#check λ (x : Nat) => x + 5

#check fun x y => if not y then x + 1 else x + 2
#check fun (g : String → Bool) (f : Nat → String) (x : Nat) => g (f x)

def doTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

structure Proof (p : Prop) : Type where
  proof : p

#check Proof

axiom add_comm (p q : Prop) : Proof (Implies (And p q) (And p q))


