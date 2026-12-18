import TaggedStationarySeries
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_square_bound {B : ℝ} (hB : 0≤B) {f : ℝ→ℂ} (hm : Measurable f)
    {L : ℝ} (hL : ∀ s, ‖f s‖≤L) :
    ‖∫ s in Icc 0 B, f s‖^2 ≤ B * ∫ s in Icc 0 B, ‖f s‖^2 := by
  let ν := volume.restrict (Icc 0 B)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hf : MemLp f 2 ν := MemLp.of_bound hm.aestronglyMeasurable L (Eventually.of_forall hL)
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) ν)
    (by simpa using (memLp_const (μ:=ν) (1:ℂ) : MemLp (fun _ : ℝ => (1:ℂ)) 2 ν))
  simp only [norm_one,mul_one,Real.one_rpow] at hh
  rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Icc,sub_zero,
    max_eq_left hB,smul_eq_mul,mul_one,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  have h0 : 0≤∫ s,‖f s‖^(2:ℝ) ∂ν := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h := (norm_integral_le_integral_norm f).trans hh
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,Real.sq_sqrt h0,Real.sq_sqrt hB, mul_comm] at hsq
  have hr (s : ℝ) : ‖f s‖^(2:ℝ)=‖f s‖^(2:ℕ) := by exact Real.rpow_two _
  simpa only [hr] using hsq

theorem stationary_time_uniform_square {Z : ℝ×Ω→ℂ} (hm : Measurable Z) {L κ B : ℝ}
    (hL : ∀ x, ‖Z x‖≤L) (hL0 : 0≤L) (hB : 0≤B)
    (hκ : ∀ s, (∫ ω,‖Z (s,ω)‖^2 ∂μ)≤κ) :
    ∃ Y : Ω→ℝ, Measurable Y ∧ Integrable Y μ ∧ (∀ ω, 0≤Y ω) ∧ (∫ ω,Y ω ∂μ)≤B^2*κ ∧
      ∀ ω t, 0≤t → t≤B → ‖∫ s in Icc 0 t,Z (s,ω)‖^2≤Y ω := by
  let ν := volume.restrict (Icc 0 B)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  let f (s : ℝ) (ω : Ω) := ‖Z (s,ω)‖^2
  have hfM : Measurable (Function.uncurry f) := hm.norm.pow_const 2
  have hfI : Integrable (Function.uncurry f) (ν.prod μ) :=
    Integrable.of_bound hfM.aestronglyMeasurable (L^2) (Eventually.of_forall (fun x => by
      simp only [Function.uncurry,f,Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2))
  have hfIM : Integrable (fun s => ∫ ω,f s ω ∂μ) ν := hfI.integral_prod_left
  let Y ω := B * ∫ s,f s ω ∂ν
  have htime : ν.real univ=B := by
    simp [ν,measureReal_restrict_apply_univ, Real.volume_real_Icc, max_eq_left hB]
  refine ⟨Y, hfM.stronglyMeasurable.integral_prod_left.measurable.const_mul _, hfI.integral_prod_right.const_mul B, ?_, ?_, ?_⟩
  · intro ω
    exact mul_nonneg hB (integral_nonneg (fun _ => sq_nonneg _))
  · dsimp only [Y]
    rw [integral_const_mul,←integral_integral_swap hfI]
    calc B * (∫ s,∫ ω,f s ω ∂μ ∂ν) ≤ B * (∫ _ : ℝ,κ ∂ν) :=
        mul_le_mul_of_nonneg_left (integral_mono hfIM (integrable_const _) hκ) hB
      _ = _ := by rw [integral_const,htime,smul_eq_mul]; ring
  · intro ω t ht htB
    have hfω : Measurable (fun s => Z (s,ω)) := hm.comp (measurable_id.prodMk measurable_const)
    have hI : Integrable (fun s => f s ω) ν :=
      Integrable.of_bound (hfω.norm.pow_const 2).aestronglyMeasurable (L^2)
        (Eventually.of_forall (fun s => by
          simp only [f,Real.norm_eq_abs]
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hL (s,ω)) 2))
    have hmono : (∫ s in Icc 0 t,f s ω)≤∫ s,f s ω ∂ν := integral_mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_right htB) le_rfl)
      (Eventually.of_forall (fun _ => sq_nonneg _)) hI
    calc _ ≤ t * (∫ s in Icc 0 t,f s ω) := integral_square_bound ht hfω (fun s => hL (s,ω))
      _ ≤ B * (∫ s,f s ω ∂ν) :=
        mul_le_mul htB hmono (integral_nonneg (fun _ => sq_nonneg _)) hB
end TaggedAlphaTwo
