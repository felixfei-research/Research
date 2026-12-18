import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

namespace WassersteinGap

def m : Nat → Int
  | 0 => 1
  | 1 => 0
  | k+2 => (k+1 : Nat) * m k

abbrev Poly := List (Nat × Nat × Int)

def add : Poly → Poly → Poly := List.append

def mul (p q : Poly) : Poly :=
  p.flatMap fun (i,j,c) => q.map fun (k,l,d) => (i+k,j+l,c*d)

def E (p : Poly) : Int :=
  p.foldl (fun s (i,j,c) => s + c * m i * m j) 0

def fx : Poly := [(2,0,1),(0,0,-1)]
def fy : Poly := [(0,2,1),(0,0,-1)]
def neg (p : Poly) : Poly := p.map fun (i,j,c) => (i,j,-c)
def wx : Poly := add [(1,3,1),(1,1,-3)] (neg (mul fx fy))
def wy : Poly := add [(3,1,1),(1,1,-3)] (neg (mul fx fy))
def A : Poly := add (mul fx fx) (mul fy fy)
def D : Poly := add (mul fx wx) (mul fy wy)
def J : Poly := add (mul wx wx) (mul wy wy)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem gramAA : E (mul A A) = 128 := by decide +kernel
theorem gramAD : E (mul A D) = -32 := by decide +kernel
theorem gramAJ : E (mul A J) = 1344 := by decide +kernel
theorem gramDD : E (mul D D) = 560 := by decide +kernel
theorem gramDJ : E (mul D J) = -6720 := by decide +kernel
theorem gramJJ : E (mul J J) = 115968 := by decide +kernel

def quartic (b : Rat) : Rat :=
  (E (mul A A) : Rat) + 4*b*(E (mul A D) : Rat) +
    b^2*(2*(E (mul A J) : Rat) + 4*(E (mul D D) : Rat)) +
    4*b^3*(E (mul D J) : Rat) + b^4*(E (mul J J) : Rat)

theorem quartic_eq (b : Rat) :
    quartic b = 128 - 128*b + 4928*b^2 - 26880*b^3 + 115968*b^4 := by
  rw [quartic,gramAA,gramAD,gramAJ,gramDD,gramDJ,gramJJ]
  ring

theorem rational_gap :
    quartic (1/64) = 8330117/65536 ∧ quartic (1/64) < 128 := by
  rw [quartic_eq]
  decide +kernel

theorem one_component : E (mul (mul fx fx) (mul fx fx)) = 60 := by decide +kernel

end WassersteinGap
#print axioms WassersteinGap.gramJJ
#print axioms WassersteinGap.quartic_eq
#print axioms WassersteinGap.rational_gap
#print axioms WassersteinGap.one_component
