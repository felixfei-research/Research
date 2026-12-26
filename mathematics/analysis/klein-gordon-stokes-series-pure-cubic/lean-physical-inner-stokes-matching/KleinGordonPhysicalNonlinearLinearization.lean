import KleinGordonPhysicalCentralProjection

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1200000
local infixl:75 " ⋆ " => wienerConvolution

/-- Exact original all-orders negative forcing difference, with explicit
fourth-order remainder after removing the cubic derivative at the common
leading state. -/
theorem physical_nonlinear_linearization
    (d : ℕ→ℂ) (A K L x : ℝ) (hA : 0≤A) (hK : 0≤K) (hL : 0≤L) (hx : 0<x)
    (hsmall : A*(K/x)≤1/4) (hd : ∀ n,‖d n‖≤A^(n+1))
    (h0 : d 0=1/3) (h1 : d 1=0) (v w a : Wiener)
    (hv : ‖v‖≤K/x) (hw : ‖w‖≤K/x) (ha : ‖a‖≤K/x)
    (hva : ‖v-a‖≤L/x^3) (hwa : ‖w-a‖≤L/x^3) :
    ‖(-innerNonlinear d v+innerNonlinear d w)+(a⋆a)⋆(v-w)‖≤
      (10*A^3*K^4+2*K*L)/x^4*‖v-w‖ := by
  have ht := inner_nonlinear_higher_difference_bound d A (K/x) hA (by positivity)
    hsmall hd h1 v w hv hw
  have hc := wiener_cubic_difference_linearization v w a (K/x) (L/x^3)
    (by positivity) (by positivity) hv hw ha hva hwa
  rw [h0] at ht
  let T := innerNonlinear d v-innerNonlinear d w-
    (1/3:ℂ) • (wienerPowerPositive v 3-wienerPowerPositive w 3)
  let S := (1/3:ℂ) • (wienerPowerPositive v 3-wienerPowerPositive w 3)-(a⋆a)⋆(v-w)
  have he : (-innerNonlinear d v+innerNonlinear d w)+(a⋆a)⋆(v-w)= -(T+S) := by
    unfold T S
    abel
  rw [he,norm_neg]
  refine ((norm_add_le _ _).trans (add_le_add ht hc)).trans_eq ?_
  field_simp <;> ring

end KGActual
#print axioms KGActual.physical_nonlinear_linearization
