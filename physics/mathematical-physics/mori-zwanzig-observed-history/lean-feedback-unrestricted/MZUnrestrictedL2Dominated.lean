import MZVectorSchwartzDenseDraft
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem norm_sq_toLp (f : ℝ → E) (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  let p := hf.toLp f
  have he := norm_sq_eq_re_inner (𝕜:=ℂ) p
  rw [MeasureTheory.L2.inner_def] at he
  change ‖p‖^2 = Complex.reCLM (∫ x, inner ℂ (p x) (p x)) at he
  rw [← Complex.reCLM.integral_comp_comm
    (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) p p)] at he
  change ‖p‖^2 = ∫ x, ‖f x‖^2
  rw [he]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change (inner ℂ (p x) (p x)).re = _
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖p x‖:ℝ):ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact congrArg (fun v : E => ‖v‖^2) hx

theorem lp_ae_dominated_sequence (f : ℝ → E) (F : ℕ → ℝ → E)
    (hf : MemLp f 2 volume) (hF : ∀ n, MemLp (F n) 2 volume)
    (g : ℝ → ℝ) (hg : Integrable g)
    (hbound : ∀ n, ∀ᵐ x ∂volume, ‖F n x-f x‖^2≤g x)
    (htend : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let S := fun n : ℕ => (hF n).toLp (F n)
  let u := hf.toLp f
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => ‖F n x-f x‖^2) volume :=
    (((hF n).sub hf).aestronglyMeasurable.norm.pow 2)
  have hbd (n : ℕ) : ∀ᵐ x ∂volume, ‖‖F n x-f x‖^2‖≤g x := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound n
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n => ‖F n x-f x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [htend] with x hx
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hx.sub (tendsto_const_nhds (x:=f x))).norm.pow 2)
  have hi := tendsto_integral_of_dominated_convergence g hm hg hbd hl
  have hn (n : ℕ) : ‖S n-u‖^2 = ∫ x, ‖F n x-f x‖^2 := by
    have hs : S n-u = ((hF n).sub hf).toLp (F n-f) := (MemLp.toLp_sub _ _).symm
    rw [hs, norm_sq_toLp]
    rfl
  have hh : Tendsto (fun n => ‖S n-u‖^2) atTop (𝓝 (0:ℝ)) := by
    simp only [hn]
    simpa using hi
  have hnorm : Tendsto (fun n => ‖S n-u‖) atTop (𝓝 (0:ℝ)) := by
    have hq := Real.continuous_sqrt.continuousAt.tendsto.comp hh
    rw [Real.sqrt_zero] at hq
    exact hq.congr (fun n => Real.sqrt_sq (norm_nonneg (S n-u)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

#print axioms lp_ae_dominated_sequence
end MZFeedbackUnrestricted
