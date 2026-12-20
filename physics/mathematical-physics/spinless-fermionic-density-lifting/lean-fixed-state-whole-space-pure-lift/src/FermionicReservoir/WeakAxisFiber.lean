import FermionicReservoir.WeakAxisProductTest
import FermionicReservoir.ScalarLocalPrimitive
import FermionicReservoir.ScalarWeakFundamental

/-!
# Actual fiber representatives from the standard first weak derivative

Pass from a single test at a time to a common conull set by taking all
centered primitives of the countable rational-interval cutoff tests.
After subtracting the genuine local primitive, the rational interval
uniqueness theorem applies. No arbitrary a.e. intersection over a
function space and no supplied continuous fiber data.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

private theorem locallyIntegrable_of_integrable_square {u : ℝ → ℝ}
    (hm : Measurable u) (hI : Integrable (fun t => u t^2) volume) :
    LocallyIntegrable u volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have h2 : IntegrableOn (fun t => u t^2) K volume := hI.integrableOn
  exact (h1.add h2).mono' hm.aestronglyMeasurable (Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    change |u t| ≤ (1 : ℝ) + u t ^ 2
    nlinarith [sq_nonneg (|u t| - (1/2:ℝ)), sq_abs (u t)])

variable {ι : Type*} [Fintype ι]

/-- Genuine coordinate-line representation, up to an unclaimed measurable selection of constants. -/
theorem weakFirstAxis_has_ae_fiber_primitive (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^2) (AxisTensorVol ι))
    (hweak : IsFirstAxisWeakDerivative b a) :
    ∀ᵐ y : (ι → ℝ) ∂volume, ∃ C : ℝ,
      (fun t : ℝ => b (t,y)) =ᵐ[volume] fun t =>
        weakLocalPrimitive (fun s => a (s,y)) t + C := by
  let J := ℚ × ℚ × ℕ
  let τ (v : J) := smoothIntervalTest (v.1 : ℝ) (v.2.1 : ℝ) v.2.2
  have hτ (v : J) : ContDiff ℝ ∞ (τ v) := smoothIntervalTest_contDiff _ _ _
  have hτK (v : J) : HasCompactSupport (τ v) := smoothIntervalTest_hasCompactSupport _ _ _
  have ψExists (v : J) := exists_centeredReferencePrimitive (τ v) (hτ v) (hτK v)
  choose ψ hψ hψK hψd using ψExists
  have hSlice : ∀ᵐ y : (ι → ℝ) ∂volume, ∀ v : J, lineTestResidual b a (ψ v) y = 0 :=
    ae_all_iff.mpr (fun v =>
      ae_lineTestResidual_zero b a hb ha hbI haI hweak (hψ v) (hψK v))
  filter_upwards [hSlice, hbI.prod_left_ae, haI.prod_left_ae] with y hy hb₂ ha₂
  let u : ℝ → ℝ := fun t => b (t,y)
  let v : ℝ → ℝ := fun t => a (t,y)
  have huv : Measurable u := hb.comp (measurable_id.prodMk measurable_const)
  have hvv : Measurable v := ha.comp (measurable_id.prodMk measurable_const)
  have hu := locallyIntegrable_of_integrable_square huv hb₂
  have hv := locallyIntegrable_of_integrable_square hvv ha₂
  let D := weakLocalPrimitive v
  have hD : Continuous D := weakLocalPrimitive_continuous hv
  let F (t : ℝ) := u t - D t
  have hF : LocallyIntegrable F volume := hu.sub hD.locallyIntegrable
  have hFm : Measurable F := huv.sub hD.measurable
  let m : ℝ := ∫ t, scalarReferenceTest t
  let A : ℝ := ∫ t, scalarReferenceTest t * F t
  let C := A/m
  have hRefF : Integrable (fun t => scalarReferenceTest t * F t) volume := by
    simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport
      scalarReferenceTest_contDiff.continuous scalarReferenceTest_hasCompactSupport
  have hτTest (k : J) : (∫ t, τ k t * (F t - C)) = 0 := by
    have hψC := (hψ k).continuous_deriv (by simp)
    have hψdK := (hψK k).deriv
    have hB : Integrable (fun t => deriv (ψ k) t * u t) volume := by
      simpa only [smul_eq_mul] using hu.integrable_smul_left_of_hasCompactSupport hψC hψdK
    have hA : Integrable (fun t => ψ k t * v t) volume := by
      simpa only [smul_eq_mul] using hv.integrable_smul_left_of_hasCompactSupport
        (hψ k).continuous (hψK k)
    have hP : Integrable (fun t => deriv (ψ k) t * D t) volume := by
      have hLoc : LocallyIntegrable D volume := hD.locallyIntegrable
      simpa only [smul_eq_mul] using hLoc.integrable_smul_left_of_hasCompactSupport hψC hψdK
    have hZero := hy k
    change (∫ t, deriv (ψ k) t * u t + ψ k t * v t) = 0 at hZero
    rw [integral_add hB hA] at hZero
    have hPair : (∫ t, deriv (ψ k) t * D t) = -(∫ t, ψ k t * v t) := by
      simpa only [D, mul_comm] using weakLocalPrimitive_weak_pairing v hv (ψ k) (hψ k) (hψK k)
    have hH : (∫ t, deriv (ψ k) t * F t) = 0 := by
      simp_rw [F, mul_sub]
      rw [integral_sub hB hP, hPair, sub_neg_eq_add, hZero]
    let M := ∫ t, τ k t
    have hc (t : ℝ) : deriv (ψ k) t * F t =
        τ k t * F t - (M/m)*(scalarReferenceTest t * F t) := by
      rw [hψd k t]
      change (τ k t - (M/m)* scalarReferenceTest t) * F t = _
      ring
    have hτF : Integrable (fun t => τ k t * F t) volume := by
      simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport
        (hτ k).continuous (hτK k)
    have hτI := (hτ k).continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (hτK k)
    simp_rw [hc] at hH
    rw [integral_sub hτF (hRefF.const_mul _), integral_const_mul] at hH
    have he (t : ℝ) : τ k t * (F t-C) = τ k t*F t - C * τ k t := by ring
    simp_rw [he]
    rw [integral_sub hτF (hτI.const_mul _), integral_const_mul]
    change (∫ t, τ k t * F t) - (A/m)*M = 0
    change (∫ t, τ k t * F t) - (M/m)*A = 0 at hH
    convert hH using 2 <;> ring
  have hFF : LocallyIntegrable (fun t => F t-C) volume := hF.sub (locallyIntegrable_const C)
  have hInt (l r : ℚ) : (∫ t in Ioo (l : ℝ) (r : ℝ), F t-C) = 0 := by
    have hlim := integral_smoothIntervalTest_tendsto (l : ℝ) (r : ℝ) (fun t => F t-C) hFF
    have hT (n : ℕ) : (∫ t, smoothIntervalTest (l : ℝ) (r : ℝ) n t * (F t-C)) = 0 :=
      hτTest (l,r,n)
    simp_rw [hT] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hAe := ae_zero_of_locallyIntegrable_rat_interval_tests (fun t => F t-C)
    (hFm.sub measurable_const) hFF hInt
  refine ⟨C, ?_⟩
  filter_upwards [hAe] with t ht
  change (u t - D t) - C = 0 at ht
  change u t = D t + C
  linarith

end FermionicReservoir
