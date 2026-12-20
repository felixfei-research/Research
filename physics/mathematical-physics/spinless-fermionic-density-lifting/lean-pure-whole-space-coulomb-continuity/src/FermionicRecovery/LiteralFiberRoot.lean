import FermionicReservoir.WeakKineticFromPairing
import FermionicReservoir.PositiveDifferencesCompactTests
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual square-root marginal and its weak kinetic energy
For a real square-integrable joint amplitude F(x,y), the pointwise fiber
L² norm is the literal square-root density. Its difference is dominated
by the joint amplitude difference on the same fiber. Integrating that
comparison and using the previously proved positive-shift/compact-test
Riesz bridge yields the actual weak derivative of the literal root.
The y variable can also encode a finite direct sum using counting measure.
-/
open MeasureTheory Set Filter Function
open scoped InnerProductSpace
namespace FermionicRecovery
set_option maxHeartbeats 900000

private theorem realLp_sq_norm_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (f : Y → ℝ) (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖^2 = ∫ y, f y^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  simp [RCLike.inner_apply,hy,pow_two]

theorem actual_real_fiber_root_diff_sq_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (f g : Y → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (Real.sqrt (∫ y, f y^2 ∂ν)-Real.sqrt (∫ y, g y^2 ∂ν))^2 ≤
      ∫ y, (f y-g y)^2 ∂ν := by
  have hF : Real.sqrt (∫ y, f y^2 ∂ν) = ‖hf.toLp f‖ := by
    rw [← realLp_sq_norm_integral f hf,Real.sqrt_sq (norm_nonneg _)]
  have hG : Real.sqrt (∫ y, g y^2 ∂ν) = ‖hg.toLp g‖ := by
    rw [← realLp_sq_norm_integral g hg,Real.sqrt_sq (norm_nonneg _)]
  have hSub : ‖hf.toLp f-hg.toLp g‖^2 = ∫ y, (f y-g y)^2 ∂ν := by
    rw [← hf.toLp_sub hg]
    exact realLp_sq_norm_integral (f-g) (hf.sub hg)
  rw [hF,hG,← hSub]
  have hD := abs_norm_sub_norm_le (hf.toLp f) (hg.toLp g)
  simpa only [sq_abs] using
    ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hD)

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def literalFiberRoot (ν : Measure Y) (u : X × Y → ℝ) (x : X) : ℝ :=
  Real.sqrt (∫ y, u (x,y)^2 ∂ν)

theorem literalFiberRoot_sq (ν : Measure Y) (u : X × Y → ℝ) (x : X) :
    literalFiberRoot ν u x ^2 = ∫ y, u (x,y)^2 ∂ν :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem literalFiberRoot_measurable (ν : Measure Y) [SigmaFinite ν]
    (u : X × Y → ℝ) (hu : Measurable u) :
    Measurable (literalFiberRoot ν u) :=
  Real.continuous_sqrt.measurable.comp (hu.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem literalFiberRoot_sq_integrable (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    (u : X × Y → ℝ) (hu₂ : Integrable (fun z => u z^2) (μ.prod ν)) :
    Integrable (fun x => literalFiberRoot ν u x^2) μ := by
  simp_rw [literalFiberRoot_sq]
  exact hu₂.integral_prod_left

theorem literalFiberRoot_actual_shift_sq_bound
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (u : X × Y → ℝ) (hu : Measurable u) (hu₂ : Integrable (fun z => u z^2) (μ.prod ν))
    (S : X → X) (hS : MeasurePreserving S μ μ) :
    (∫ x, (literalFiberRoot ν u (S x)-literalFiberRoot ν u x)^2 ∂μ) ≤
      ∫ z, (u (S z.1,z.2)-u z)^2 ∂(μ.prod ν) := by
  let R := literalFiberRoot ν u
  let f (z : X × Y) := u (S z.1,z.2)
  let Q (z : X × Y) := (f z-u z)^2
  have hMP := hS.prod (MeasurePreserving.id ν)
  have hfM : Measurable f := hu.comp hMP.measurable
  have hf₂ : Integrable (fun z => f z^2) (μ.prod ν) := hMP.integrable_comp_of_integrable hu₂
  have hQ : Integrable Q (μ.prod ν) := by
    have hF := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr hf₂
    have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
    exact (memLp_two_iff_integrable_sq (hF.sub hU).aestronglyMeasurable).mp (hF.sub hU)
  have hR : Measurable R := literalFiberRoot_measurable ν u hu
  have hR₂ := literalFiberRoot_sq_integrable μ ν u hu₂
  have hS₂ : Integrable (fun x => R (S x)^2) μ := hS.integrable_comp_of_integrable hR₂
  have hDiff : Integrable (fun x => (R (S x)-R x)^2) μ := by
    have hRL := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr hR₂
    have hSL := (memLp_two_iff_integrable_sq (hR.comp hS.measurable).aestronglyMeasurable).mpr hS₂
    exact (memLp_two_iff_integrable_sq (hSL.sub hRL).aestronglyMeasurable).mp (hSL.sub hRL)
  have hEach : ∀ᵐ x ∂μ, (R (S x)-R x)^2 ≤ ∫ y, Q (x,y) ∂ν := by
    filter_upwards [hf₂.prod_right_ae,hu₂.prod_right_ae] with x hX hY
    have hLf := (memLp_two_iff_integrable_sq
      (hfM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hX
    have hLu := (memLp_two_iff_integrable_sq
      (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hY
    exact actual_real_fiber_root_diff_sq_le (fun y => f (x,y)) (fun y => u (x,y)) hLf hLu
  calc
    _ ≤ ∫ x, ∫ y, Q (x,y) ∂ν ∂μ := integral_mono_ae hDiff hQ.integral_prod_left hEach
    _ = _ := (integral_prod _ hQ).symm

end Product

section WeakRoot
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
variable (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ] (ν : Measure Y) [SigmaFinite ν]

theorem literalFiberRoot_derivative_from_true_joint_shift
    (u : X × Y → ℝ) (hu : Measurable u) (hu₂ : Integrable (fun z => u z^2) (μ.prod ν))
    (v : X) (K : ℝ) (hK : 0 ≤ K)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hJoint : ∀ h : ℝ, 0 < h →
      (∫ z, (u (z.1+h • v,z.2)-u z)^2 ∂(μ.prod ν)) ≤ h^2*K) :
    ∃ q : X → ℝ, Measurable q ∧ Integrable (fun x => q x^2) μ ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) v (literalFiberRoot ν u) q ∧
      (∫ x, q x^2 ∂μ) ≤ K := by
  let R := literalFiberRoot ν u
  have hRM : Measurable R := literalFiberRoot_measurable ν u hu
  have hRI : Integrable (fun x => R x^2) μ := literalFiberRoot_sq_integrable μ ν u hu₂
  have hR₂ := (memLp_two_iff_integrable_sq hRM.aestronglyMeasurable).mpr hRI
  have hShift (h : ℝ) (hh : 0 < h) :
      (∫ x, (R (x+h • v)-R x)^2 ∂μ) ≤ h^2*K :=
    (literalFiberRoot_actual_shift_sq_bound μ ν u hu hu₂ _ (hTr (h • v))).trans (hJoint h hh)
  have hPair := FermionicReservoir.compact_test_pairing_of_actual_positive_differences
    R hRM hRI v K hK hTr hShift
  obtain ⟨q,hqM,hqI,hqW,hqK⟩ :=
    FermionicReservoir.weakDirectionalDerivative_of_bounded_test_pairing v R hR₂
      (Real.sqrt K) (Real.sqrt_nonneg K) hPair
  exact ⟨q,hqM,hqI,hqW,by simpa only [Real.sq_sqrt hK] using hqK⟩

end WeakRoot
end FermionicRecovery
