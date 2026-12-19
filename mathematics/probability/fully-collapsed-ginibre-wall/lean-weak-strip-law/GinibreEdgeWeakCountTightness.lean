import GinibreEdgeWeakActualCount

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section

theorem edgeActual_count_transform_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P)
    (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s r : ℝ) (ha : Real.sqrt 2 ≤ a) (hr : 0 ≤ r) (HT : ∀ v, EdgeHermiteStripInput v) :
    Tendsto (fun n => ∫ x, Real.exp (-r*(edgeChartStripCount n s x:ℝ)) ∂(edgeChartProbability n a))
      atTop (𝓝 (∫ x, Real.exp (-r*(D.count s x:ℝ)) ∂ν)) := by
  have hm : MeasurableSet (edgeStrip s) := measurableSet_Ici.prod measurableSet_Ici
  have hT := edgeActual_strip_Laplace_to_actual_marked_Airy ν F₂ P Ai H hcut D a s ha HT
    ((edgeStrip s).indicator (fun _ => r)) (measurable_const.indicator hm)
    (fun _ => indicator_nonneg (fun _ _ => hr) _) (fun p hp => indicator_of_notMem hp _)
  simp_rw [edgeActual_strip_count_laplace,edgeAiry_strip_count_laplace,integral_complex_ofReal] at hT
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hT

theorem edgeCount_transform_tendsto_one {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (N : Y → ℕ) (hN : Measurable N) :
    Tendsto (fun m : ℕ => ∫ x, Real.exp (-(1/(m+1:ℝ))*(N x:ℝ)) ∂μ) atTop (𝓝 1) := by
  have hm (m : ℕ) :
      Measurable (fun x => Real.exp (-(1/(m+1:ℝ))*(N x:ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_of_countable (fun n : ℕ => (n:ℝ)) |>.comp hN))
  have ht : Tendsto (fun m : ℕ => 1/(m+1:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have H := tendsto_integral_of_dominated_convergence (fun _ : Y => (1:ℝ))
    (fun m => (hm m).aestronglyMeasurable) (integrable_const (μ := μ) _)
    (fun m => Filter.Eventually.of_forall (fun x => show ‖Real.exp (-(1/(m+1:ℝ))*(N x:ℝ))‖ ≤ 1 by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
    (f := fun _ => (1:ℝ)) (Filter.Eventually.of_forall (fun x => by
      simpa using (ht.neg.mul_const (N x:ℝ)).rexp))
  simpa using H

theorem edgeCount_markov_small_transform {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (N : Y → ℕ) (hN : Measurable N) (m : ℕ) :
    (1-Real.exp (-1)) * μ.real {x | m+1 ≤ N x} ≤
      1 - ∫ x, Real.exp (-(1/(m+1:ℝ))*(N x:ℝ)) ∂μ := by
  let S : Set Y := {x | m+1 ≤ N x}
  let f (x : Y) := Real.exp (-(1/(m+1:ℝ))*(N x:ℝ))
  have hS : MeasurableSet S := measurableSet_le measurable_const hN
  have hfm : Measurable f :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_of_countable (fun n : ℕ => (n:ℝ)) |>.comp hN))
  have hb (x : Y) : f x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  have hInt : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hb x))
  have hc (x : Y) : S.indicator (fun _ => 1-Real.exp (-1)) x ≤ 1-f x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      apply sub_le_sub_left
      apply Real.exp_le_exp.mpr
      have hx' : (m:ℝ)+1 ≤ (N x:ℝ) := by exact_mod_cast hx
      change -(1/(m+1:ℝ)) * (N x:ℝ) ≤ -1
      rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,one_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using hx')
    · rw [Set.indicator_of_notMem hx]
      exact sub_nonneg.mpr (hb x)
  have HI := integral_mono ((integrable_const _).indicator hS) ((integrable_const _).sub hInt) hc
  change (∫ x, S.indicator (fun _ => 1-Real.exp (-1)) x ∂μ) ≤
    (∫ x, 1-f x ∂μ) at HI
  rw [integral_indicator hS,integral_const,integral_sub (integrable_const _) hInt,integral_const,
    show μ.real univ = 1 by simp [Measure.real],one_smul,smul_eq_mul] at HI
  simpa only [Measure.real,Measure.restrict_apply_univ,S,f,mul_comm] using HI

theorem edgeActual_and_reference_count_tight {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P)
    (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ v, EdgeHermiteStripInput v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ν.real {x | m+1 ≤ D.count s x} < ε ∧
      ∀ᶠ n in atTop, (edgeChartProbability n a).real {x | m+1 ≤ edgeChartStripCount n s x} < ε := by
  let c := 1-Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have T := edgeCount_transform_tendsto_one ν (D.count s) (D.count_measurable s)
  obtain ⟨m,hm⟩ := (T.eventually (Ioi_mem_nhds (show 1-ε*c/2 < 1 by linarith [mul_pos hε hc]))).exists
  let r : ℝ := 1/(m+1:ℝ)
  have hm' : 1 - ε*c/2 < ∫ x, Real.exp (-r*(D.count s x:ℝ)) ∂ν := hm
  refine ⟨m,?_,?_⟩
  · have h := edgeCount_markov_small_transform ν (D.count s) (D.count_measurable s) m
    apply (lt_of_mul_lt_mul_left ?_ hc.le)
    change c * ν.real {x | m+1 ≤ D.count s x} < c*ε
    change c * ν.real {x | m+1 ≤ D.count s x} ≤ 1 - ∫ x, Real.exp (-r*(D.count s x:ℝ)) ∂ν at h
    linarith [mul_pos hε hc]
  · have TA := edgeActual_count_transform_tendsto ν P Ai F₂ H hcut D a s r ha
      (by dsimp [r]; positivity) HT
    filter_upwards [TA.eventually (Ioi_mem_nhds hm')] with n hn
    have hn' : 1 - ε*c/2 < ∫ x, Real.exp (-r*(edgeChartStripCount n s x:ℝ)) ∂(edgeChartProbability n a) := hn
    have h := edgeCount_markov_small_transform (edgeChartProbability n a)
      (edgeChartStripCount n s) (edgeChartStripCount_measurable n s) m
    apply (lt_of_mul_lt_mul_left ?_ hc.le)
    change c * (edgeChartProbability n a).real {x | m+1 ≤ edgeChartStripCount n s x} < c*ε
    change c * (edgeChartProbability n a).real {x | m+1 ≤ edgeChartStripCount n s x} ≤
      1 - ∫ x, Real.exp (-r*(edgeChartStripCount n s x:ℝ)) ∂(edgeChartProbability n a) at h
    linarith [mul_pos hε hc]

#print axioms edgeActual_and_reference_count_tight

end
end GinibreWall
