import Lean

theorem kernel_smoke : (2 : Nat) + 2 = 4 := by decide

theorem scalar_smoke (a b : Int) (h : a % 2 = b % 2) :
    (a + b) / 2 + (a - b) / 2 = a := by omega

#print axioms kernel_smoke
#print axioms scalar_smoke
