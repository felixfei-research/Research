import Lean

/-!
# Arithmetic in the quantum Pascal descent

Unconditional integer identities and universally quantified domain lemmas
from the manuscript. This file does not define quantum binomials or prove
the published product identity or the character-positivity bases.
-/

set_option autoImplicit false

namespace QuantumPascal.Parameters

def P (b α β L : Int) : Int := b - β - α * (L - 1)
def Q (b α β L : Int) : Int := b - α - β * (L - 1)
def delta (α β : Int) : Int := β - α
def X (a b α L : Int) : Int := a + b - α * (L - 1)
def K (b α β L : Int) : Int := 2 * b - (α + β) * L
def aNew (α L r : Int) : Int := r - α * (L - 1)
def bNew (b α β L r : Int) : Int := P b α β L + delta α β - aNew α L r
def gTop (b α β L r t : Int) : Int :=
  (aNew α L r + t * α) + (bNew b α β L r - t * β)
def gBottom (α L r t : Int) : Int := aNew α L r + t * α

macro "parameter_arithmetic" : tactic =>
  `(tactic| (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.mul_comm] at *; omega))

theorem pq_difference (b α β L : Int) :
    P b α β L - Q b α β L = delta α β * (L - 2) := by
  unfold P Q delta
  parameter_arithmetic

theorem p_shift (b α β L : Int) :
    P b α β L + delta α β = b - α * L := by
  unfold P delta
  parameter_arithmetic

theorem q_shift (b α β L : Int) :
    Q b α β L - delta α β = b - β * L := by
  unfold Q delta
  parameter_arithmetic

theorem k_sum (b α β L : Int) :
    P b α β L + Q b α β L = K b α β L := by
  unfold P Q K
  parameter_arithmetic

theorem new_right_side (b α β L r : Int) :
    bNew b α β L r = b - r - α := by
  unfold bNew P delta aNew
  parameter_arithmetic

theorem endpoint_difference (b α β L r : Int) :
    bNew b α β L r - L * β =
      (Q b α β L - delta α β) - (r + α) := by
  unfold bNew P Q delta aNew
  parameter_arithmetic

theorem g_top_zero (b α β L r : Int) :
    gTop b α β L r 0 = P b α β L + delta α β := by
  unfold gTop bNew aNew
  parameter_arithmetic

theorem g_top_one (b α β L r : Int) :
    gTop b α β L r 1 = P b α β L := by
  unfold gTop bNew aNew delta
  parameter_arithmetic

theorem g_top_penultimate (b α β L r : Int) :
    gTop b α β L r (L - 1) = Q b α β L := by
  unfold gTop bNew aNew P Q delta
  parameter_arithmetic

theorem g_top_last (b α β L r : Int) :
    gTop b α β L r L = Q b α β L - delta α β := by
  unfold gTop bNew aNew P Q delta
  parameter_arithmetic

theorem g_bottom_zero (α L r : Int) :
    gBottom α L r 0 = r - α * (L - 1) := by
  unfold gBottom aNew
  parameter_arithmetic

theorem g_bottom_one (α L r : Int) :
    gBottom α L r 1 = r - α * (L - 2) := by
  unfold gBottom aNew
  parameter_arithmetic

theorem g_bottom_penultimate (α L r : Int) :
    gBottom α L r (L - 1) = r := by
  unfold gBottom aNew
  parameter_arithmetic

theorem g_bottom_last (α L r : Int) :
    gBottom α L r L = r + α := by
  unfold gBottom aNew
  parameter_arithmetic

/- Slack makes all lower bounds explicit without nonlinear automation. -/
theorem p_slack (α β L z : Int) :
    P ((α + β) * L + z) α β L = z + α + β * (L - 1) := by
  unfold P
  parameter_arithmetic

theorem q_slack (α β L z : Int) :
    Q ((α + β) * L + z) α β L = z + β + α * (L - 1) := by
  unfold Q
  parameter_arithmetic

theorem p_shift_slack (α β L z : Int) :
    P ((α + β) * L + z) α β L + delta α β = z + β * L := by
  unfold P delta
  parameter_arithmetic

theorem q_shift_slack (α β L z : Int) :
    Q ((α + β) * L + z) α β L - delta α β = z + α * L := by
  unfold Q delta
  parameter_arithmetic

theorem x_outer_slack (a α β L z : Int) :
    X a ((α + β) * L + z) α L - α = a + β * L + z := by
  unfold X
  parameter_arithmetic

theorem k_slack (α β L z : Int) :
    K ((α + β) * L + z) α β L = (α + β) * L + 2 * z := by
  unfold K
  parameter_arithmetic

theorem new_endpoint_valid (b α β L r : Int)
    (hfirst : 0 ≤ r - α * (L - 1))
    (hlast : r + α ≤ Q b α β L - delta α β) :
    0 ≤ aNew α L r ∧ L * β ≤ bNew b α β L r := by
  constructor
  · exact hfirst
  · have h := endpoint_difference b α β L r
    omega

theorem coefficient_tops_positive (α β L z : Int)
    (hα : 0 < α) (hβ : 0 < β) (hL : 2 ≤ L) (hz : 0 ≤ z) :
    0 < P ((α + β) * L + z) α β L ∧
    0 < Q ((α + β) * L + z) α β L ∧
    0 < P ((α + β) * L + z) α β L + delta α β ∧
    0 < Q ((α + β) * L + z) α β L - delta α β := by
  have h1 := p_slack α β L z
  have h2 := q_slack α β L z
  have h3 := p_shift_slack α β L z
  have h4 := q_shift_slack α β L z
  have hαL := Int.mul_pos hα (show 0 < L by omega)
  have hβL := Int.mul_pos hβ (show 0 < L by omega)
  have hαLm := Int.mul_pos hα (show 0 < L - 1 by omega)
  have hβLm := Int.mul_pos hβ (show 0 < L - 1 by omega)
  omega

theorem outer_h_nonnegative (a α β L z : Int)
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hz : 0 ≤ z) :
    0 ≤ X a ((α + β) * L + z) α L - α := by
  have h := x_outer_slack a α β L z
  have hβL := Int.mul_nonneg hβ hL
  omega

theorem total_lower_nonnegative (α β L z : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hz : 0 ≤ z) :
    0 ≤ K ((α + β) * L + z) α β L := by
  have h := k_slack α β L z
  have habL := Int.mul_nonneg (show 0 ≤ α + β by omega) hL
  omega

theorem product_inputs_nonnegative (α β L z : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 2 ≤ L) (hz : 0 ≤ z) :
    0 ≤ ((α + β) * L + z) - (α + β) ∧
    0 ≤ ((α + β) * L + z) - (α + β) * (L - 1) ∧
    0 ≤ ((α + β) * L + z) - (α + β) * L := by
  have hmul := Int.mul_nonneg (show 0 ≤ α + β by omega)
    (show 0 ≤ L - 1 by omega)
  parameter_arithmetic

theorem shifted_negative_term (α L r : Int)
    (hα : 0 < α) (hL : 2 ≤ L) (hr : r < 0) :
    r - α * (L - 1) < 0 := by
  have hmul := Int.mul_pos hα (show 0 < L - 1 by omega)
  omega

theorem outer_support_cutoff (b α β L r : Int)
    (hr : Q b α β L - β < r) :
    Q b α β L - delta α β < r + α := by
  unfold delta
  omega

theorem intermediate_sides_valid (a b α β L t : Int)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hend : L * β ≤ b) (ht : 0 ≤ t) (htL : t ≤ L) :
    0 ≤ a + t * α ∧ 0 ≤ b - t * β := by
  have hleft := Int.mul_nonneg ht hα
  have hright := Int.mul_le_mul_of_nonneg_right htL hβ
  omega

theorem strict_nat_descent (u v : Nat) (hu : 0 < u) (huv : u < v) :
    (v - u) + u = v ∧ (v - u) + u < u + v := by
  omega

#print axioms pq_difference
#print axioms p_shift
#print axioms q_shift
#print axioms k_sum
#print axioms new_right_side
#print axioms endpoint_difference
#print axioms g_top_zero
#print axioms g_top_one
#print axioms g_top_penultimate
#print axioms g_top_last
#print axioms g_bottom_zero
#print axioms g_bottom_one
#print axioms g_bottom_penultimate
#print axioms g_bottom_last
#print axioms p_slack
#print axioms q_slack
#print axioms p_shift_slack
#print axioms q_shift_slack
#print axioms x_outer_slack
#print axioms k_slack
#print axioms new_endpoint_valid
#print axioms coefficient_tops_positive
#print axioms outer_h_nonnegative
#print axioms total_lower_nonnegative
#print axioms product_inputs_nonnegative
#print axioms shifted_negative_term
#print axioms outer_support_cutoff
#print axioms intermediate_sides_valid
#print axioms strict_nat_descent

end QuantumPascal.Parameters
