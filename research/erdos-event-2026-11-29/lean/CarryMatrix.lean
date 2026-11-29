import Init

namespace Erdos396.CarryMatrix

/-- Backward digit transfer for an odd base `2*h+1`: the two components
are the weights starting with incoming carry zero and one, respectively. -/
def transfer (h x u v : Nat) : Nat × Nat :=
  ((h+1)*u+h*x*v, h*u+(h+1)*x*v)

def fullBlock (h x : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | r+1 => transfer h x (fullBlock h x r).1 (fullBlock h x r).2

/-- Clearing the determinant term gives a subtraction-free recurrence. -/
theorem transfer_identity (h x u v : Nat) :
    (transfer h x (transfer h x u v).1 (transfer h x u v).2).1 + (2*h+1)*x*u =
    (h+1)*(1+x)*(transfer h x u v).1 := by
  simp only [transfer]
  grind

theorem fullBlock_recurrence (h x r : Nat) :
    (fullBlock h x (r+2)).1 + (2*h+1)*x*(fullBlock h x r).1 =
    (h+1)*(1+x)*(fullBlock h x (r+1)).1 := by
  exact transfer_identity h x _ _

end Erdos396.CarryMatrix
