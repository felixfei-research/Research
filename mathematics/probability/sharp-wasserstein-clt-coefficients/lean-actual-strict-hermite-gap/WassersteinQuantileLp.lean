import WassersteinQuantileLaw
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.Real.ConjExponents

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1300000

def quantileVelocity (n : ℕ) (x : ℝ) := (normalizedQuantile (n+1) x-x)/scale (n+1)

theorem quantile_meas (n : ℕ) (hn : 0<n) : Measurable (normalizedQuantile n) :=
  (show Monotone (normalizedQuantile n) from fun x y h =>
    (lawCDF_strictMono n hn).le_iff_le.mp (by
      rw [lawCDF_quantile_inverse n hn x,lawCDF_quantile_inverse n hn y]
      exact gaussianCDF_strictMono.monotone h)).measurable

theorem velocity_meas (n : ℕ) : Measurable (quantileVelocity n) :=
  ((quantile_meas (n+1) (by omega)).sub measurable_id).div_const _

theorem memLp_hermite (p : ℝ≥0∞) (hp : 1≤p) (hp' : p≠∞) :
    MemLp hermiteDisplacement p (gaussianReal 0 1) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have h2 : (2:ℝ≥0∞)*p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp'
  have hq0 : 0<p.toReal := ENNReal.toReal_pos hp0 hp'
  haveI : ENNReal.HolderTriple (2*p) (2*p) p := ENNReal.HolderTriple.of_toReal (by
    simp only [ENNReal.toReal_mul]
    norm_num
    constructor <;> try positivity
    field_simp <;> ring)
  have H : MemLp (fun x : ℝ => x) (2*p) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ h2
  have H₂ : MemLp (fun x : ℝ => x*x) p (gaussianReal 0 1) := H.mul H
  unfold hermiteDisplacement
  simpa only [pow_two] using (H₂.sub (memLp_const (1:ℝ))).const_mul hermiteA

theorem bounded_q_uniformly_p {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : ℕ → α → ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p<q) (hq : q≠∞)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hC : ∃ M : ℝ≥0, ∀ n, eLpNorm (f n) q μ ≤ M) :
    UnifIntegrable f p μ := by
  obtain ⟨M,hM⟩ := hC
  let r := 1/p.toReal-1/q.toReal
  have hpt : p≠∞ := (hpq.trans_le le_top).ne
  have hp0 : 0<p.toReal := ENNReal.toReal_pos (by exact (lt_of_lt_of_le zero_lt_one hp).ne') hpt
  have hr : 0<r := by
    unfold r
    have E := (ENNReal.toReal_lt_toReal hpt hq).2 hpq
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hp0 E)
  intro ε hε
  let δ := (ε/((M:ℝ)+1))^(1/r)
  have hδ : 0<δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  refine ⟨δ,hδ,fun i s hs hμs => ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ.restrict s) hpq.le ((hm i).mono_measure (Measure.restrict_le_self))
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  refine H.trans ((mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hM i))
    (ENNReal.rpow_le_rpow hμs hr.le)).trans ?_)
  have he : δ^r = ε/((M:ℝ)+1) := by
    unfold δ
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hr),Real.rpow_one]
  have ee : ENNReal.ofReal δ ^ r = ENNReal.ofReal (ε/((M:ℝ)+1)) :=
    (ENNReal.ofReal_rpow_of_nonneg hδ.le hr.le).trans (congrArg ENNReal.ofReal he)
  rw [ee,← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show 0≤(M:ℝ) from M.coe_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

/-- The higher-moment input is a bound on the actual scalar normalized quantile velocities
(the input from the higher-exponent scalar estimate in the manuscript); it is not their convergence. -/
theorem actual_quantile_Lp {p q : ℝ≥0∞} (hp : 1≤p) (hpq : p<q) (hq : q≠∞)
    (higher_moment : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M) :
    Tendsto (fun n => eLpNorm (quantileVelocity n-hermiteDisplacement) p (gaussianReal 0 1))
      atTop (𝓝 0) := by
  have hpt : p≠∞ := (hpq.trans_le le_top).ne
  have hm n := (velocity_meas n).aestronglyMeasurable (μ := gaussianReal 0 1)
  refine tendsto_Lp_finite_of_tendsto_ae hp hpt hm (memLp_hermite p hp hpt)
    (bounded_q_uniformly_p _ hp hpq hq hm higher_moment) ?_
  exact Filter.Eventually.of_forall fun x =>
    (actual_quantile_pointwise x).comp (tendsto_add_atTop_nat 1)

end HermiteGap
