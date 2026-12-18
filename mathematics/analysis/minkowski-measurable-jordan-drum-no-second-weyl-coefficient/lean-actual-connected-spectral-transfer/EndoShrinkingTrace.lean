import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory Filter Topology

noncomputable section
namespace EndoConnected

theorem shrinking_trace_is_zero {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    (W : ℕ→Set B) (hW : Tendsto (fun n => μ (W n)) atTop (𝓝 0))
    (T : ℕ→Lp ℝ 2 μ) (t : Lp ℝ 2 μ) (hT : Tendsto T atTop (𝓝 t))
    (outside : ∀ n, ∀ᵐ x ∂μ, x∉W n → T n x=0) : t=0 := by
  have hm := tendstoInMeasure_of_tendsto_Lp hT
  have hz : TendstoInMeasure μ (fun n x => T n x) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun n=>zero_le _) ?_
    intro n
    apply measure_mono_ae
    filter_upwards [outside n] with x hx
    intro hmem
    by_contra hn
    change ε≤‖T n x-0‖ at hmem
    rw [hx hn,sub_zero,norm_zero] at hmem
    exact (not_le_of_gt hε) hmem
  apply Lp.ext
  exact (tendstoInMeasure_ae_unique hm hz).trans (Lp.coeFn_zero ℝ 2 μ).symm

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakSeq (f : ℕ → H) (x : H) : Prop :=
  ∀ L : H →L[ℝ] ℝ, Tendsto (fun n=> L (f n)) atTop (𝓝 (L x))

theorem weak_norm_le_bound (f : ℕ→H) (x : H) (h : WeakSeq f x) (G : H→L[ℝ] E)
    (b : ℝ) (hb : 0≤b) (hBound : ∀ n, ‖G (f n)‖≤b) : ‖G x‖≤b := by
  by_cases hx : G x=0
  · simpa [hx] using hb
  let L := (innerSL ℝ (G x)).comp G
  have hLim := h L
  have hl (n : ℕ) : L (f n) ≤ ‖G x‖*b := by
    change ⟪G x, G (f n)⟫_ℝ≤_
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound n) (norm_nonneg _))
  have hI := le_of_tendsto hLim (Eventually.of_forall hl)
  change ⟪G x,G x⟫_ℝ ≤ _ at hI
  rw [real_inner_self_eq_norm_sq,pow_two] at hI
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp hI

theorem weak_linear_combo {k : ℕ} (f : ℕ→Fin k→H) (x : Fin k→H)
    (hw : ∀ i, WeakSeq (fun n=>f n i) (x i)) (a : Fin k→ℝ) :
    WeakSeq (fun n=>∑ i,a i • f n i) (∑ i,a i • x i) := by
  intro L
  simp only [map_sum,map_smul,smul_eq_mul]
  exact tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.mul (hw i L))

#print axioms shrinking_trace_is_zero
#print axioms weak_norm_le_bound
end EndoConnected
