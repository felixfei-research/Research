import GinibreEdgeWeakStripLaplace
import GinibreEdgeWeakCounting

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical

def edgeChartStripIndex (n : ℕ) (s : ℝ) (x : EdgeConfig n) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => edgeChartPoint n x i ∈ edgeStrip s)

def edgeChartStripCount (n : ℕ) (s : ℝ) (x : EdgeConfig n) : ℕ :=
  (edgeChartStripIndex n s x).card

lemma edgeChartStripCount_measurable (n : ℕ) (s : ℝ) : Measurable (edgeChartStripCount n s) := by
  have h (i : Fin (n+1)) :
      MeasurableSet {x | edgeChartPoint n x i ∈ edgeStrip s} :=
    edgeChartPoint_measurable n i (measurableSet_Ici.prod measurableSet_Ici)
  have he : edgeChartStripCount n s = fun x => ∑ i : Fin (n+1),
      ({x | edgeChartPoint n x i ∈ edgeStrip s} : Set (EdgeConfig n)).indicator (fun _ => (1:ℕ)) x := by
    funext x
    simp [edgeChartStripCount,edgeChartStripIndex,Set.indicator]
  rw [he]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (h i))

lemma edgeChart_integral_probability (n : ℕ) (a : ℝ) (F : EdgeConfig n → ℂ) :
    (∫ x,F x ∂(edgeChartProbability n a)) =
      bulkOriginalChartExpectation n (Real.sqrt 2) a F := by
  unfold edgeChartProbability bulkOriginalChartExpectation
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
      (f := fun x : EdgeConfig n => ENNReal.ofReal (edgeChartDensity n a x))
      (ENNReal.measurable_ofReal.comp (edgeChartDensity_measurable n a)) (by simp) F]
  simp_rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal (edgeChartZ_pos n a).le,
    ENNReal.toReal_ofReal (edgeChartDensity_nonneg n a _)]
  change (edgeChartZ n a)⁻¹ • (∫ x, edgeChartDensity n a x • F x ∂_) =
    (∫ x, F x*(edgeChartDensity n a x:ℂ) ∂_)/(∫ x, (edgeChartDensity n a x:ℂ) ∂_)
  rw [integral_complex_ofReal]
  simp_rw [Complex.real_smul,mul_comm]
  rw [Complex.ofReal_inv,div_eq_mul_inv]
  exact mul_comm _ _

lemma edgeActual_strip_count_laplace (n : ℕ) (a s r : ℝ) :
    edgeActualMicroscopicLaplace n a ((edgeStrip s).indicator (fun _ => r)) =
      ∫ x, (Real.exp (-r*(edgeChartStripCount n s x:ℝ)):ℂ) ∂(edgeChartProbability n a) := by
  rw [edgeActualMicroscopicLaplace_exponential_expectation]
  change (bulkOriginalChartExpectation n (Real.sqrt 2) a
    (fun x => ((Real.exp (-∑ i, (edgeStrip s).indicator (fun _ => r) (edgeChartPoint n x i)):ℝ):ℂ))) = _
  rw [← edgeChart_integral_probability]
  apply integral_congr_ae
  filter_upwards [] with x
  change ((Real.exp (-∑ i, (edgeStrip s).indicator (fun _ => r) (edgeChartPoint n x i)):ℝ):ℂ) = _
  congr 2
  simp only [edgeChartStripCount,edgeChartStripIndex,Set.indicator,← Finset.sum_filter]
  simp [mul_comm,neg_mul]

lemma edgeAiry_strip_count_laplace
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ) (D : EdgeUnmarkedAiryStripData ν K F₂)
    (a s r : ℝ) (ha : 0 < a) :
    edgeAiryStripLaplace ν K F₂ D a s ha ((edgeStrip s).indicator (fun _ => r)) =
      ∫ x, (Real.exp (-r*(D.count s x:ℝ)):ℂ) ∂ν := by
  let μ := edgeExpMarks a ha
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  unfold edgeAiryStripLaplace
  have hf := integral_fun_fst (ν := μ) (μ := ν)
    (f := fun x : Ω => (Real.exp (-r*(D.count s x:ℝ)):ℂ))
  have he : μ.real univ = 1 := by simp [Measure.real]
  rw [he,one_smul] at hf
  rw [← hf]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_lower s),
    Measure.quasiMeasurePreserving_snd.ae (edgeExpMarks_nonneg a ha)] with z hz hu
  have he : (∏ i ∈ Finset.range (D.count s z.1),
      (Real.exp (-(edgeStrip s).indicator (fun _ => r) (z.2 i,D.height s i z.1)):ℂ)) =
      ∏ _i ∈ Finset.range (D.count s z.1), (Real.exp (-r):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Set.indicator_of_mem (show (z.2 i,D.height s i z.1) ∈ edgeStrip s
      from ⟨hu i,(hz i (Finset.mem_range.mp hi)).le⟩)]
  rw [he,← Complex.ofReal_prod,← Real.exp_sum]
  congr 2
  simp [mul_comm,neg_mul]

end
end GinibreWall
