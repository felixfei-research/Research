import FermionicReservoir.EuclideanWeakAxis

/-!
# Recover the genuine weak test identity from actual coordinate primitives

This is the reverse-to-test direction needed after multiplying genuine
line primitives by the grid. Individual test restrictions to a line
are compactly supported, and full product integrability comes from L²
and the actual derivative of the original compact test, not assumptions
on a measurable selection of additive constants.
-/

open Set Filter MeasureTheory
open scoped ContDiff

namespace FermionicReservoir

variable {ι : Type*} [Fintype ι]

private theorem reassemble_local_integrable_from_sq {a : ℝ → ℝ}
    (hM : Measurable a) (hI : Integrable (fun t => a t^2) volume) :
    LocallyIntegrable a volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply (hOne.add hI.integrableOn).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a t| - (1/2:ℝ)), sq_abs (a t)]

private theorem test_partial_from_fderiv {φ : ℝ × (ι → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × (ι → ℝ)) :
    deriv (fun t => φ (t,z.2)) z.1 = fderiv ℝ φ z (1,0) := by
  have hLine : HasDerivAt (fun t : ℝ => (t,z.2)) ((1:ℝ),(0 : ι → ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (HasFDerivAt.comp_hasDerivAt z.1
    ((hφ.differentiable (by simp) z).hasFDerivAt) hLine).deriv

theorem firstAxisWeakDerivative_of_ae_localPrimitives (u a : ℝ × (ι → ℝ) → ℝ)
    (hu : Measurable u) (ha : Measurable a)
    (huI : Integrable (fun z => u z^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z^2) (AxisTensorVol ι))
    (hLine : ∀ᵐ y : (ι → ℝ) ∂volume, ∃ C : ℝ,
      (fun t : ℝ => u (t,y)) =ᵐ[volume] fun t => weakLocalPrimitive (fun s => a (s,y)) t+C) :
    IsFirstAxisWeakDerivative u a := by
  intro φ hφ hK
  let D (z : ℝ × (ι → ℝ)) := deriv (fun t => φ (t,z.2)) z.1
  have hD : D = (fun z => fderiv ℝ φ z (1,0)) := funext (test_partial_from_fderiv hφ)
  have hDC : Continuous D := by
    rw [hD]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDK : HasCompactSupport D := by
    rw [hD]
    exact hK.fderiv_apply ℝ (1,0)
  have hDI : Integrable (fun z => D z^2) (AxisTensorVol ι) :=
    (hDC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hDK.mul_right)
  have hφI : Integrable (fun z => φ z^2) (AxisTensorVol ι) :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right)
  have hB : Integrable (fun z => D z * u z) (AxisTensorVol ι) :=
    integrable_mul_of_integrable_squares hDC.measurable hu hDI huI
  have hA : Integrable (fun z => φ z * a z) (AxisTensorVol ι) :=
    integrable_mul_of_integrable_squares hφ.continuous.measurable ha hφI haI
  have hFib : ∀ᵐ y : (ι → ℝ) ∂volume,
      (∫ t, D (t,y)*u (t,y)) = -(∫ t, φ (t,y)*a (t,y)) := by
    filter_upwards [hLine, haI.prod_left_ae] with y hy ha₂
    obtain ⟨C, hC⟩ := hy
    let ψ (t : ℝ) := φ (t,y)
    let q (t : ℝ) := a (t,y)
    let P := weakLocalPrimitive q
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hψK : HasCompactSupport ψ := by
      apply HasCompactSupport.of_support_subset_isCompact (hK.isCompact.image continuous_fst)
      intro t ht
      exact ⟨(t,y), subset_tsupport _ ht, rfl⟩
    have hq : LocallyIntegrable q volume :=
      reassemble_local_integrable_from_sq (ha.comp (measurable_id.prodMk measurable_const)) ha₂
    have hΨd := hψ.continuous_deriv (by simp)
    have hΨdI : Integrable (deriv ψ) volume :=
      hΨd.integrable_of_hasCompactSupport hψK.deriv
    have hPI : Integrable (fun t => deriv ψ t * P t) volume := by
      have hPL : LocallyIntegrable P volume := (weakLocalPrimitive_continuous hq).locallyIntegrable
      simpa only [smul_eq_mul] using hPL.integrable_smul_left_of_hasCompactSupport hΨd hψK.deriv
    change (∫ t, deriv ψ t*u (t,y)) = -(∫ t, ψ t*q t)
    calc
      _ = ∫ t, deriv ψ t*(P t+C) := by
        apply integral_congr_ae
        filter_upwards [hC] with t h
        exact congrArg (fun w : ℝ => deriv ψ t*w) (show u (t,y)=P t+C from h)
      _ = ∫ t, deriv ψ t*P t := by
        have hre (t : ℝ) : deriv ψ t*(P t+C) = deriv ψ t*P t+C*deriv ψ t := by ring
        simp_rw [hre]
        rw [integral_add hPI (hΨdI.const_mul _), integral_const_mul,
          compactSmooth_integral_deriv_zero hψ hψK, mul_zero, add_zero]
      _ = _ := by simpa only [mul_comm, P] using weakLocalPrimitive_weak_pairing q hq ψ hψ hψK
  calc
    _ = ∫ y : (ι → ℝ), ∫ t, D (t,y)*u (t,y) := integral_prod_symm _ hB
    _ = ∫ y : (ι → ℝ), -(∫ t, φ (t,y)*a (t,y)) := integral_congr_ae hFib
    _ = -(∫ y : (ι → ℝ), ∫ t, φ (t,y)*a (t,y)) := integral_neg _
    _ = _ := congrArg Neg.neg (integral_prod_symm _ hA).symm

end FermionicReservoir
