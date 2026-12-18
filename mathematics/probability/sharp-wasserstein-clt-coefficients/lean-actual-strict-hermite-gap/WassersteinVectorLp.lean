import WassersteinQuantileLp
import WassersteinUniformLaw
import Mathlib.Analysis.Normed.Lp.ProdLp

open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

abbrev E2 := WithLp 2 (ℝ×ℝ)
abbrev E2mk (a b : ℝ) : E2 := toLp 2 (a,b)

theorem E2_norm (a b : ℝ) : ‖E2mk a b‖ = Real.sqrt (a^2+b^2) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.norm_eq_abs]

theorem E2_norm_le_add (a b : ℝ) : ‖E2mk a b‖ ≤ ‖a‖+‖b‖ := by
  have e : E2mk a b = E2mk a 0 + E2mk 0 b := by
    apply WithLp.ofLp_injective
    simp
  rw [e]
  exact (norm_add_le _ _).trans_eq (by simp [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd])

theorem E2_pair_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ℝ≥0∞) (hp : 1≤p) {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => E2mk (f x) (g x)) p μ ≤ eLpNorm f p μ+eLpNorm g p μ := by
  let F (x : α) : E2 := E2mk (f x) 0
  let G (x : α) : E2 := E2mk 0 (g x)
  have H : (fun x => E2mk (f x) (g x)) = F+G := by
    funext x
    apply WithLp.ofLp_injective
    simp [F,G,Pi.add_apply]
  rw [H]
  have hFx : Continuous (fun a : ℝ => E2mk a 0) := by fun_prop
  have hGx : Continuous (fun b : ℝ => E2mk 0 b) := by fun_prop
  refine (eLpNorm_add_le (hFx.comp_aestronglyMeasurable hf) (hGx.comp_aestronglyMeasurable hg) hp).trans_eq ?_
  congr 1
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => WithLp.norm_toLp_fst _ _ _ _)
  · exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => WithLp.norm_toLp_snd _ _ _ _)

def pairedVelocity (n : ℕ) (z : ℝ×ℝ) : E2 :=
  E2mk (quantileVelocity n z.1) (quantileVelocity n z.2)
def polynomialVelocity (z : ℝ×ℝ) : E2 :=
  E2mk (hermiteDisplacement z.1) (hermiteDisplacement z.2)

theorem pairedVelocity_Lp {p q : ℝ≥0∞} (hp : 1≤p) (hpq : p<q) (hq : q≠∞)
    (higher_moment : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M) :
    Tendsto (fun n => eLpNorm (pairedVelocity n-polynomialVelocity) p gaussian2)
      atTop (𝓝 0) := by
  have H := actual_quantile_Lp hp hpq hq higher_moment
  have H0 := H.add H
  rw [zero_add] at H0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H0 (Eventually.of_forall fun _ => zero_le _) ?_
  apply Eventually.of_forall
  intro n
  let w := quantileVelocity n-hermiteDisplacement
  have hm : Measurable w := (velocity_meas n).sub (by unfold hermiteDisplacement; fun_prop)
  have h₁ : MeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) gaussian2 (gaussianReal 0 1) :=
    ⟨measurable_fst,by simp [gaussian2]⟩
  have h₂ : MeasurePreserving (Prod.snd : ℝ×ℝ→ℝ) gaussian2 (gaussianReal 0 1) :=
    ⟨measurable_snd,by simp [gaussian2]⟩
  have he : pairedVelocity n - polynomialVelocity = fun z => E2mk (w z.1) (w z.2) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [he]
  refine (E2_pair_eLpNorm_le p hp ((hm.comp measurable_fst).aestronglyMeasurable)
    ((hm.comp measurable_snd).aestronglyMeasurable)).trans_eq ?_
  exact congrArg₂ (·+·) (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable h₁)
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable h₂)

theorem polynomialVelocity_memLp (p : ℝ≥0∞) (hp : 1≤p) (hpt : p≠∞) :
    MemLp polynomialVelocity p gaussian2 := by
  have H := memLp_hermite p hp hpt
  have h₁ : MeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) gaussian2 (gaussianReal 0 1) :=
    ⟨measurable_fst,by simp [gaussian2]⟩
  have h₂ : MeasurePreserving (Prod.snd : ℝ×ℝ→ℝ) gaussian2 (gaussianReal 0 1) :=
    ⟨measurable_snd,by simp [gaussian2]⟩
  have H₁ := H.comp_measurePreserving h₁
  have H₂ := H.comp_measurePreserving h₂
  have hM : Measurable polynomialVelocity := by unfold polynomialVelocity E2mk hermiteDisplacement; fun_prop
  exact ⟨hM.aestronglyMeasurable,(E2_pair_eLpNorm_le p hp H₁.1 H₂.1).trans_lt
    (ENNReal.add_lt_top.mpr ⟨H₁.2,H₂.2⟩)⟩

end HermiteGap
