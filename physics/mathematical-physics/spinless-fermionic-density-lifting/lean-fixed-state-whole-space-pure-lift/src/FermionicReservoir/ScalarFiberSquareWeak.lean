import FermionicReservoir.WeakAxisProductTest
import FermionicReservoir.ScalarLocalPrimitive
import FermionicReservoir.ScalarPrimitiveSquare
import FermionicReservoir.ScalarWeakFundamental

/-!
# Weak square rule derived from a literal coordinate-line primitive

The one-dimensional argument uses an exact atomless triangle Fubini
identity for the indefinite integral. No smoothness or weak chain rule
for the original amplitude is assumed.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

private theorem intervalIntegrable_of_locallyIntegrable_real {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (s t : ℝ) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  exact (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

private theorem locallyIntegrable_of_integrable_square_real {f : ℝ → ℝ}
    (hm : Measurable f) (hI : Integrable (fun t => f t^2) volume) :
    LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have h2 : IntegrableOn (fun t => f t^2) K volume := hI.integrableOn
  exact (h1.add h2).mono' hm.aestronglyMeasurable (Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    change |f t| ≤ (1 : ℝ) + f t ^ 2
    nlinarith [sq_nonneg (|f t| - (1/2:ℝ)), sq_abs (f t)])

theorem shiftedPrimitive_square_increment (a : ℝ → ℝ)
    (hA : LocallyIntegrable a volume) (C : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    (weakLocalPrimitive a r + C)^2 - (weakLocalPrimitive a l + C)^2 =
      ∫ t in l..r, 2*(weakLocalPrimitive a t + C)*a t := by
  let B (t : ℝ) := weakLocalPrimitive a t + C
  let Q (t : ℝ) := ∫ s in l..t, a s
  have hI (s t : ℝ) := intervalIntegrable_of_locallyIntegrable_real hA s t
  have hQ : Continuous Q :=
    intervalIntegral.continuous_primitive (fun s t => hI s t) l
  have hb (t : ℝ) : B t = B l + Q t := by
    unfold B weakLocalPrimitive Q
    linarith [intervalIntegral.integral_add_adjacent_intervals (hI 0 l) (hI l t)]
  have hAQ : IntervalIntegrable (fun t => a t * Q t) volume l r := by
    rw [intervalIntegrable_iff]
    exact ((hA.integrableOn_isCompact isCompact_uIcc).mul_continuousOn hQ.continuousOn
      isCompact_uIcc).mono_set uIoc_subset_uIcc
  have he (t : ℝ) : 2*B t*a t = (2*B l)*a t + 2*(a t * Q t) := by
    rw [hb t]
    ring
  change B r ^ 2 - B l ^ 2 = ∫ t in l..r, 2*B t*a t
  rw [hb r]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hI l r).const_mul _) (hAQ.const_mul _),
       intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hs := intervalIntegral_primitive_square hlr a (hI l r)
  change (B l + Q r)^2 - B l^2 = (2*B l)*Q r + _
  rw [← hs]
  change (B l + Q r)^2 - B l^2 = (2*B l)*Q r + (Q r)^2
  ring

theorem scalar_weak_square_from_fiber_primitive (u a : ℝ → ℝ) (uM : Measurable u)
    (aM : Measurable a) (uI : Integrable (fun t => u t^2) volume)
    (aI : Integrable (fun t => a t^2) volume) (C : ℝ)
    (hU : u =ᵐ[volume] fun t => weakLocalPrimitive a t + C) :
    ScalarWeakDerivative (fun t => u t^2) (fun t => 2*u t*a t) := by
  have hA := locallyIntegrable_of_integrable_square_real aM aI
  let B (t : ℝ) := weakLocalPrimitive a t + C
  let j (t : ℝ) := 2*u t*a t
  have hJI : Integrable j volume := by
    simpa only [j, mul_assoc] using (integrable_mul_of_integrable_squares uM aM uI aI).const_mul 2
  have hJloc := hJI.locallyIntegrable
  have hAE : (fun t => 2*B t*a t) =ᵐ[volume] j := by
    filter_upwards [hU] with t ht
    dsimp only [B, j]
    rw [ht]
  have hInterval (l r : ℝ) (hlr : l ≤ r) :
      B r^2 - B l^2 = ∫ t in l..r, j t := by
    rw [shiftedPrimitive_square_increment a hA C hlr,
      intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
    exact setIntegral_congr_ae measurableSet_Ioc (hAE.mono fun _ ht _ => ht)
  have hSquare (t : ℝ) : B t^2 = B 0^2 + weakLocalPrimitive j t := by
    unfold weakLocalPrimitive
    by_cases ht : 0 ≤ t
    · linarith [hInterval 0 t ht]
    · rw [intervalIntegral.integral_symm (f := j) t (0 : ℝ)]
      linarith [hInterval t 0 (le_of_not_ge ht)]
  intro φ hφ hφK
  have hφ'C := hφ.continuous_deriv (by simp)
  have hφ'K := hφK.deriv
  have hφ'I := hφ'C.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hφ'K
  have hIntP : Integrable (fun t => deriv φ t * weakLocalPrimitive j t) volume := by
    have hLocal : LocallyIntegrable (weakLocalPrimitive j) volume :=
      (weakLocalPrimitive_continuous hJloc).locallyIntegrable
    simpa only [smul_eq_mul] using hLocal.integrable_smul_left_of_hasCompactSupport hφ'C hφ'K
  calc
    (∫ t, deriv φ t * u t^2) = ∫ t, deriv φ t * B t^2 := by
      apply integral_congr_ae
      filter_upwards [hU] with t ht
      rw [ht]
    _ = ∫ t, B 0^2 * deriv φ t + deriv φ t * weakLocalPrimitive j t := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change deriv φ t * B t^2 = B 0^2 * deriv φ t + deriv φ t * weakLocalPrimitive j t
        calc
          _ = deriv φ t * (B 0^2 + weakLocalPrimitive j t) :=
            congrArg (fun r : ℝ => deriv φ t * r) (hSquare t)
          _ = _ := by ring
    _ = ∫ t, deriv φ t * weakLocalPrimitive j t := by
      rw [integral_add (hφ'I.const_mul _) hIntP, integral_const_mul,
        compactSmooth_integral_deriv_zero hφ hφK, mul_zero, zero_add]
    _ = _ := by
      simpa only [mul_comm, j] using weakLocalPrimitive_weak_pairing j hJloc φ hφ hφK

end FermionicReservoir
