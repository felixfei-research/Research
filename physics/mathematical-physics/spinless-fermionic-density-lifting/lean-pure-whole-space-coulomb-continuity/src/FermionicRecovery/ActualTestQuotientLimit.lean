import FermionicReservoir.WeakKineticFromPairing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual positive difference quotients converge against genuine smooth tests
The discrete adjoint and its compact support tube are the same as in the
verified reservoir's bounded-testing analogue. Here we retain the
actual directional limit (including sign), not just its absolute bound.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
namespace FermionicRecovery
open FermionicReservoir

set_option maxHeartbeats 750000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem test_square_integrable {φ : X → ℝ} (hC : Continuous φ) (hK : HasCompactSupport φ) :
    Integrable (fun x => φ x^2) μ :=
  (hC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right)

private theorem l2_integrable_product {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun x => f x^2) μ) (hgi : Integrable (fun x => g x^2) μ) :
    Integrable (fun x => f x*g x) μ := by
  refine ((hfi.add hgi).div_const 2).mono' (hf.mul hg).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖f x*g x‖ ≤ (f x^2+g x^2)/2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith only [sq_nonneg (|f x|-|g x|), sq_abs (f x), sq_abs (g x)]

noncomputable def positiveShiftStep (k : ℕ) : ℝ := 1/((k : ℝ)+1)

theorem positiveShiftStep_pos (k : ℕ) : 0 < positiveShiftStep k := by
  unfold positiveShiftStep
  positivity

private theorem positiveShiftStep_le_one (k : ℕ) : positiveShiftStep k ≤ 1 := by
  simpa only [positiveShiftStep, one_div] using
    (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (k : ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg k)))

private theorem positiveShiftStep_tendsto_right :
    Tendsto positiveShiftStep atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun k => positiveShiftStep_pos k)⟩

private theorem controlCompactTestQuotients (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (v : X) :
    ∃ K : Set X, IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x (h : ℝ), 0 < h → h ≤ 1 →
        ‖(φ (x-h • v)-φ x)/h‖ ≤ K.indicator (fun _ => C) x := by
  let D := fderiv ℝ φ
  have hDC : Continuous D := hφ.continuous_fderiv (by simp)
  have hDK : HasCompactSupport D := hK.fderiv ℝ
  have hDCpt : IsCompact (tsupport D) := hDK
  obtain ⟨M,hM⟩ := (hDCpt.image hDC.norm).bddAbove
  have hUD (x : X) : ‖D x‖ ≤ max 0 M := by
    by_cases hx : x ∈ tsupport D
    · exact (hM (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · have hz : D x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hz]
  have hFCpt : IsCompact (tsupport φ) := hK
  obtain ⟨R,hR⟩ := hFCpt.isBounded.subset_closedBall (0 : X)
  let K : Set X := Metric.closedBall 0 (R+‖v‖)
  refine ⟨K, isCompact_closedBall _ _, max 0 M*‖v‖, by positivity, ?_⟩
  intro x h hh h₁
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := φ) (s := (univ : Set X)) (fun z _ => hφ.differentiable (by simp) z)
      (fun z _ => hUD z) convex_univ (mem_univ x) (mem_univ (x-h • v))
    have he : (x-h • v)-x = -(h • v) := by abel
    rw [he, norm_neg, norm_smul, Real.norm_of_nonneg hh.le] at hLip
    rw [norm_div, Real.norm_of_nonneg hh.le]
    apply (div_le_iff₀ hh).mpr
    exact hLip.trans_eq (by ring)
  · rw [indicator_of_notMem hx]
    have hxNorm : R+‖v‖ < ‖x‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hx₀ : x ∉ tsupport φ := by
      intro ht
      have hhx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ht
      linarith [norm_nonneg v]
    have hx₁ : x-h • v ∉ tsupport φ := by
      intro ht
      have hhx : ‖x-h • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ht
      have htN : ‖h • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hh.le]
        exact mul_le_of_le_one_left (norm_nonneg _) h₁
      have hAdd : ‖x‖ ≤ ‖x-h • v‖ + ‖h • v‖ := by
        convert norm_add_le (x-h • v) (h • v) using 1
        abel
      linarith
    rw [image_eq_zero_of_notMem_tsupport hx₀, image_eq_zero_of_notMem_tsupport hx₁]
    simp

private theorem fixed_shift_discrete_pairing (u φ : X → ℝ)
    (hu : Measurable u) (huI : Integrable (fun x => u x^2) μ)
    (hφ : Measurable φ) (hφI : Integrable (fun x => φ x^2) μ)
    (v : X) (h : ℝ)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ) :
    (∫ x, ((u (x+h • v)-u x)/h)*φ x ∂μ) =
    ∫ x, ((φ (x-h • v)-φ x)/h)*u x ∂μ := by
  let V := h • v
  have hP := hTr V
  have hM := hTr (-V)
  have hI₁ : Integrable (fun x => u (x+V)*φ x) μ :=
    l2_integrable_product (hu.comp hP.measurable) hφ (hP.integrable_comp_of_integrable huI) hφI
  have hI₂ := l2_integrable_product hu hφ huI hφI
  have hI₃ : Integrable (fun x => φ (x-V)*u x) μ := by
    simpa only [Function.comp_apply, sub_eq_add_neg] using
      l2_integrable_product (hφ.comp hM.measurable) hu (hM.integrable_comp_of_integrable hφI) huI
  have hI₄ := l2_integrable_product hφ hu hφI huI
  have hEq : (∫ x, u (x+V)*φ x ∂μ) = ∫ x, φ (x-V)*u x ∂μ := by
    have he : MeasurePreserving (MeasurableEquiv.addRight V) μ μ := hP
    have hCE := he.integral_comp' (fun x => φ (x - V)*u x)
    change (∫ x, φ ((x+V)-V)*u (x+V) ∂μ) = _ at hCE
    simpa only [add_sub_cancel_right, mul_comm] using hCE
  calc
    _ = (∫ x, u (x+V)*φ x-u x*φ x ∂μ)/h := by
      rw [← integral_div]
      congr 1
      funext x
      dsimp [V]
      ring
    _ = ((∫ x, u (x+V)*φ x ∂μ) - (∫ x, u x*φ x ∂μ))/h := by
      rw [integral_sub hI₁ hI₂]
    _ = ((∫ x, φ (x-V)*u x ∂μ) - (∫ x, φ x*u x ∂μ))/h := by
      rw [hEq, show (fun x => u x*φ x) = (fun x => φ x*u x) from funext (fun x => mul_comm _ _)]
    _ = _ := by
      rw [← integral_sub hI₃ hI₄, ← integral_div]
      congr 1
      funext x
      dsimp [V]
      ring

theorem actual_shiftQuotient_smooth_literal_limit (u : X → ℝ)
    (hu : Measurable u) (huI : Integrable (fun x => u x^2) μ)
    (v : X) (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) :
    Tendsto (fun k => ∫ x, ((u (x+positiveShiftStep k • v)-u x)/positiveShiftStep k)*φ x ∂μ)
      atTop (𝓝 (-(∫ x, fderiv ℝ φ x v*u x ∂μ))) := by
  let F (k : ℕ) (x : X) := ((φ (x-positiveShiftStep k • v)-φ x)/positiveShiftStep k)*u x
  let G (k : ℕ) (x : X) := (u (x+positiveShiftStep k • v)-u x)/positiveShiftStep k
  have hφI := test_square_integrable (μ := μ) hφ.continuous hφK
  have hPair (k : ℕ) : (∫ x, G k x*φ x ∂μ) = ∫ x, F k x ∂μ :=
    fixed_shift_discrete_pairing u φ hu huI hφ.continuous.measurable hφI v (positiveShiftStep k) hTr
  obtain ⟨S,hSC,C,hC,hTest⟩ := controlCompactTestQuotients φ hφ hφK v
  have hFI (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    have hShift : Measurable (fun x : X => x-positiveShiftStep k • v) := by
      simpa only [sub_eq_add_neg] using (hTr (-(positiveShiftStep k • v))).measurable
    exact ((((hφ.continuous.measurable.comp hShift).sub
      hφ.continuous.measurable).div_const _).mul hu).aestronglyMeasurable
  have huS : IntegrableOn (fun x => ‖u x‖) S μ := by
    have hone : IntegrableOn (fun _ : X => (1 : ℝ)) S μ :=
      integrableOn_const hSC.measure_lt_top.ne (by finiteness)
    refine ((huI.integrableOn.add hone).div_const 2).mono' hu.norm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      change ‖‖u x‖‖ ≤ (u x^2+1)/2
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      nlinarith only [sq_nonneg (|u x|-1), sq_abs (u x)]
  let W := S.indicator (fun x => C*‖u x‖)
  have hWI : Integrable W μ := (integrable_indicator_iff hSC.isClosed.measurableSet).2
    (huS.const_mul C)
  have hWF (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ W x := Eventually.of_forall fun x => by
    unfold F W
    rw [norm_mul]
    have hT := hTest x _ (positiveShiftStep_pos k) (positiveShiftStep_le_one k)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx] at hT ⊢
      exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    · rw [indicator_of_notMem hx] at hT ⊢
      simpa only [zero_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg (u x))
  have hFL : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (-(fderiv ℝ φ x v*u x))) :=
    Eventually.of_forall fun x => by
      let T (t : ℝ) := x+t • (-v)
      have hTd : HasDerivAt T (-v) 0 := by
        simpa only [T, one_smul, zero_add, id] using
          (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const (-v))
      have h0 : x = T (0 : ℝ) := by simp [T]
      have hd : HasDerivAt (φ ∘ T) (fderiv ℝ φ x (-v)) (0 : ℝ) :=
        (hφ.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hTd h0
      have h := (hd.tendsto_slope_zero_right.comp positiveShiftStep_tendsto_right).mul
        (tendsto_const_nhds (x := u x))
      simpa [F, T, Function.comp_apply, smul_neg, ← sub_eq_add_neg, smul_eq_mul, div_eq_mul_inv, mul_comm, neg_mul] using h
  have hT := tendsto_integral_of_dominated_convergence W hFI hWI hWF hFL
  simp_rw [integral_neg] at hT
  exact hT.congr (fun k => (hPair k).symm)

theorem actual_shiftQuotient_smooth_pairing_limit (u a : X → ℝ)
    (hu : Measurable u) (huI : Integrable (fun x => u x^2) μ)
    (v : X) (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hW : IsWeakDirectionalDerivative (μ := μ) v u a)
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) :
    Tendsto (fun k => ∫ x, ((u (x+positiveShiftStep k • v)-u x)/positiveShiftStep k)*φ x ∂μ)
      atTop (𝓝 (∫ x, φ x*a x ∂μ)) := by
  have h := actual_shiftQuotient_smooth_literal_limit u hu huI v hTr φ hφ hφK
  rw [hW φ hφ hφK,neg_neg] at h
  exact h

end FermionicRecovery
