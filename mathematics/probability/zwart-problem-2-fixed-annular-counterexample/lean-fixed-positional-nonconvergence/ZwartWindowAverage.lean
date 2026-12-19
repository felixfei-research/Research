import ZwartResetContradiction
import ZwartRewardClock
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace ZwartFixed
noncomputable section

def windowAverage (x : ℝ→ℝ) (M : ℝ) : ℝ := (∫ t in 0..M, x t)/M

lemma intervalBoundedIntegral (f : ℝ→ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x|≤B) (a b : ℝ) : IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.mpr
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by rw [Measure.restrict_apply_univ,Set.uIoc,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall (by simpa [Real.norm_eq_abs] using hB))

theorem average_of_window_fclt (E : ℕ→ℝ→ℝ) (u : ℝ→ℝ) (B : ℝ)
    (hMeas : ∀ n, Measurable (E n)) (hB : ∀ n t, |E n t|≤B)
    (hF : ∀ t≥0, Tendsto (fun n=>E n t) atTop (𝓝 (u t)))
    {M : ℝ} (hM : 0<M) :
    Tendsto (fun n=>windowAverage (E n) M) atTop (𝓝 (windowAverage u M)) := by
  unfold windowAverage
  simp_rw [integral_of_le hM.le]
  apply Tendsto.div_const
  exact tendsto_integral_of_dominated_convergence (fun _=>B)
    (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall (by simpa [Real.norm_eq_abs] using hB n))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hF t ht.1.le)

theorem reset_controls_average
    (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) {B : ℝ} (hB : 0≤B)
    (hMeas : ∀ n, Measurable (E n)) (hVal : ∀ n t, |E n t|≤B)
    (hStat : ∀ n, |S n|≤B) (hReset : LateReset S E) :
    ∀ ε>0, ∃ M₀≥0, ∀ M≥M₀, 0<M →
      ∀ᶠ n : ℕ in atTop, |S n-windowAverage (E n) M|≤ε := by
  intro ε hε
  obtain ⟨T,hT,hResetT⟩ := hReset (ε/2) (by positivity)
  refine ⟨max T (4*B*T/ε), (le_max_left _ _).trans' hT,?_⟩
  intro M hM hMpos
  have hTM : T≤M := (le_max_left _ _).trans hM
  have hMbig : 4*B*T/ε≤M := (le_max_right _ _).trans hM
  filter_upwards [hResetT] with n hn
  let g := fun t=>S n-E n t
  have hgm : Measurable g := measurable_const.sub (hMeas n)
  have hgB (x : ℝ) : |g x|≤2*B := by
    exact (abs_sub _ _).trans (by linarith [hVal n x,hStat n])
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := intervalBoundedIntegral g hgm hgB a b
  have hgabs (a b : ℝ) : IntervalIntegrable (fun t=>|g t|) volume a b := by
    simpa [Real.norm_eq_abs] using (hgi a b).norm
  have h₁ : |∫ t in 0..T, g t|≤T*(2*B) := by
    apply (abs_integral_le_integral_abs hT).trans
    have h := integral_mono_on hT (hgabs 0 T) (intervalIntegrable_const (c:=2*B))
      (fun t _=>hgB t)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  have h₂ : |∫ t in T..M, g t|≤(M-T)*(ε/2) := by
    apply (abs_integral_le_integral_abs hTM).trans
    have h := integral_mono_on hTM (hgabs T M) (intervalIntegrable_const (c:=ε/2))
      (fun t ht=>hn t ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  have hs : |∫ t in 0..M, g t|≤M*ε := by
    rw [← integral_add_adjacent_intervals (hgi 0 T) (hgi T M)]
    have hbd := abs_add_le (∫ t in 0..T, g t) (∫ t in T..M, g t)
    have hh := (div_le_iff₀ hε).mp hMbig
    nlinarith only [h₁,h₂,hbd,hh,mul_nonneg hT hε.le]
  have he : (∫ t in 0..M,g t)=M*(S n-windowAverage (E n) M) := by
    unfold g windowAverage
    rw [integral_sub intervalIntegrable_const (intervalBoundedIntegral (E n) (hMeas n) (hVal n) _ _)]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp
  rw [he,abs_mul,abs_of_pos hMpos] at hs
  exact le_of_mul_le_mul_left hs hMpos

theorem stationary_limit_from_window_averages
    (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) (u : ℝ→ℝ) (target B : ℝ)
    (hB : 0≤B) (hMeas : ∀ n, Measurable (E n)) (hVal : ∀ n t, |E n t|≤B)
    (hStat : ∀ n, |S n|≤B) (hReset : LateReset S E)
    (hF : ∀ t≥0, Tendsto (fun n=>E n t) atTop (𝓝 (u t)))
    (hLong : Tendsto (windowAverage u) atTop (𝓝 target)) :
    Tendsto S atTop (𝓝 target) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨M₀,hM₀,havg⟩ := reset_controls_average S E hB hMeas hVal hStat hReset (ε/3) (by positivity)
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.1 hLong (ε/3) (by positivity))
  let M := max (M₀+1) M₁
  have hM : 0<M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMle : M₀≤M := (by linarith : M₀≤M₀+1).trans (le_max_left _ _)
  have hA := Metric.tendsto_nhds.1 (average_of_window_fclt E u B hMeas hVal hF hM) (ε/3) (by positivity)
  filter_upwards [havg M hMle hM,hA] with n hn hn'
  have hB' := hM₁ M (le_max_right _ _)
  rw [Real.dist_eq] at hn' hB' ⊢
  have ht := abs_sub_le (S n) (windowAverage (E n) M) target
  have ht' := abs_sub_le (windowAverage (E n) M) (windowAverage u M) target
  linarith
end
end ZwartFixed
