import NeutralFrohlichActualLongRadiusDerivative
import NeutralFrohlichActualCutoffLipschitz

/-! True Lipschitz estimate for the long field in inverse squared
radius. Cancellation of the singular factor is explicit. The
difference vanishes outside the union of the two cutoff balls. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

def longFieldAtInvSq (q t:ℝ):ℝ :=
  coulombPrefactor*((1-actualUnitCutoff (t*q))*t⁻¹-2*q*deriv actualUnitCutoff (t*q))

lemma actual_long_field_inv_sq (R:ℝ) (hR:0<R) (a y:PhysSpace):
    scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a y =
      longFieldAtInvSq ((R⁻¹)^2) (‖y-a‖^2) := by
  rw [actual_scaled_L_literal R hR]
  unfold longFieldAtInvSq
  simp [div_eq_mul_inv,inv_pow]

theorem actual_long_field_inv_sq_lipschitz (p q t:ℝ) (hp:0≤p) (ht:0≤t):
    |longFieldAtInvSq q t-longFieldAtInvSq p t|≤
      coulombPrefactor*cutoffMass⁻¹*(3+2*p*t)*|q-p| := by
  let D:=cutoffMass⁻¹
  have hD:0≤D:=inv_nonneg.mpr cutoff_mass_pos.le
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hχ:|actualUnitCutoff (t*q)-actualUnitCutoff (t*p)|≤D*t*|q-p|:=by
    have h:=actual_cutoff_lipschitz (t*q) (t*p)
    rw [←mul_sub,abs_mul,abs_of_nonneg ht] at h
    simpa [D,mul_assoc] using h
  have hd:|deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p)|≤D*t*|q-p|:=by
    have h:=actual_cutoff_deriv_lipschitz (t*q) (t*p)
    rw [←mul_sub,abs_mul,abs_of_nonneg ht] at h
    simpa [D,mul_assoc] using h
  have h1 : |(actualUnitCutoff (t*p)-actualUnitCutoff (t*q))*t⁻¹|≤D*|q-p|:=by
    by_cases hz:t=0
    · simp [hz];positivity
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ht),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_right hχ (inv_nonneg.mpr ht)).trans_eq ?_
    field_simp [hz]
  have h2 : |(q-p)*deriv actualUnitCutoff (t*q)|≤|q-p| *D:=by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (actual_unit_cutoff_deriv_bounded _) (abs_nonneg _)
  have h3 : |p*(deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p))|≤p*D*t*|q-p|:=by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hd hp).trans_eq (by ring)
  unfold longFieldAtInvSq
  have he:coulombPrefactor*((1-actualUnitCutoff (t*q))*t⁻¹-2*q*deriv actualUnitCutoff (t*q))-
    coulombPrefactor*((1-actualUnitCutoff (t*p))*t⁻¹-2*p*deriv actualUnitCutoff (t*p)) =
    coulombPrefactor*((actualUnitCutoff (t*p)-actualUnitCutoff (t*q))*t⁻¹-
      2*((q-p)*deriv actualUnitCutoff (t*q)+p*(deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p)))):=by ring
  rw [he,abs_mul,abs_of_nonneg hc]
  have h4 := abs_add_le ((q-p)*deriv actualUnitCutoff (t*q)) (p*(deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p)))
  have h5 := abs_sub ((actualUnitCutoff (t*p)-actualUnitCutoff (t*q))*t⁻¹)
    (2*((q-p)*deriv actualUnitCutoff (t*q)+p*(deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p))))
  rw [abs_mul] at h5
  norm_num at h5
  rw [abs_of_nonneg ht] at h5
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ht)] at h1
  have hh : |(actualUnitCutoff (t*p)-actualUnitCutoff (t*q))*t⁻¹-
      2*((q-p)*deriv actualUnitCutoff (t*q)+p*(deriv actualUnitCutoff (t*q)-deriv actualUnitCutoff (t*p)))|
      ≤ D*(3+2*p*t)*|q-p| := by nlinarith only [h1,h2,h3,h4,h5]
  exact (mul_le_mul_of_nonneg_left hh hc).trans_eq (by unfold D;ring)

theorem actual_long_field_difference_exterior (R S:ℝ) (hR:0<R) (hS:0<S)
    (a y:PhysSpace) (hr:R≤‖y-a‖) (hs:S≤‖y-a‖):
    scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a y =
      scaledShortProfile S ((S⁻¹)^2) fixedRadialLong a y := by
  have h1 : 1≤‖y-a‖^2/R^2:=by
    apply (le_div_iff₀ (pow_pos hR 2)).2
    simpa using pow_le_pow_left₀ hR.le hr 2
  have h2 : 1≤‖y-a‖^2/S^2:=by
    apply (le_div_iff₀ (pow_pos hS 2)).2
    simpa using pow_le_pow_left₀ hS.le hs 2
  rw [actual_scaled_L_literal R hR a y,actual_scaled_L_literal S hS a y]
  have ht1:cutoffB<‖y-a‖^2/R^2:=by unfold cutoffB;linarith
  have ht2:cutoffB<‖y-a‖^2/S^2:=by unfold cutoffB;linarith
  have htail:∀ t>cutoffB,actualUnitCutoff t=0:=fun t ht=>actual_unit_cutoff_right t ht.le
  simp [htail _ ht1,htail _ ht2,cutoff_deriv_zero_on_open_tail _ _ 0 htail ht1,
    cutoff_deriv_zero_on_open_tail _ _ 0 htail ht2]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_long_field_inv_sq
#print axioms NeutralFrohlichGram.actual_long_field_inv_sq_lipschitz
#print axioms NeutralFrohlichGram.actual_long_field_difference_exterior
