import CircleAngle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Real MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace VirasoroCircleLift

universe u
section Integration
variable {H : Type} {E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def parameterPartial (F : H × ℝ → E) (x : H × ℝ) : H →L[ℝ] E :=
  (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ H ℝ)

theorem parameterPartial_smooth {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterPartial F) := by
  have h := (contDiff_infty_iff_fderiv.mp hF).2
  exact h.clm_comp contDiff_const

theorem parameterPartial_hasFDeriv {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) (x : H) (t : ℝ) :
    HasFDerivAt (fun y => F (y,t)) (parameterPartial F (x,t)) x := by
  have h := (hF.differentiable (by simp) (x,t)).hasFDerivAt
  have hi : HasFDerivAt (fun y : H => (y,t)) (ContinuousLinearMap.inl ℝ H ℝ) x := by
    simpa using ((ContinuousLinearMap.inl ℝ H ℝ).hasFDerivAt (x:=x)).add_const (0,t)
  exact h.comp x hi

theorem smoothIntegral_hasFDeriv {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) (x : H) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (y,t))
      (∫ t in (0:ℝ)..1, parameterPartial F (x,t)) x := by
  let D := parameterPartial F
  have hD := (parameterPartial_smooth hF).continuous
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hK.image hD.norm).bddAbove
  have hBd (y : H) (hy : y ∈ Metric.ball x 1) (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖D (y,t)‖ ≤ C := by
    apply hC
    exact ⟨(y,t), ⟨Metric.ball_subset_closedBall hy,
      Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)⟩,rfl⟩
  have hFt (y : H) : Continuous (fun t => F (y,t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hDt : Continuous (fun t => D (x,t)) := hD.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=volume) (F:=fun y t => F (y,t)) (F':=fun y t => D (y,t))
    (a:=0) (b:=1) (bound:=fun _ => C) zero_lt_one
    (Filter.Eventually.of_forall fun y => (hFt y).aestronglyMeasurable)
    ((hFt x).intervalIntegrable _ _) hDt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht y hy => hBd y hy t ht)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t _ y _ => parameterPartial_hasFDeriv hF y t)

theorem smoothIntegral {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (y,t)) := by
  rw [contDiff_infty]
  suffices Hn : ∀ n : ℕ, ∀ {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (F' : H × ℝ → E'), ContDiff ℝ ∞ F' →
      ContDiff ℝ n (fun y => ∫ t in (0:ℝ)..1, F' (y,t)) from fun n => Hn n F hF
  intro n
  induction n with
  | zero =>
    intro E' _ _ _ F' hF'
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun x => (smoothIntegral_hasFDeriv hF' x).continuousAt))
  | succ n ih =>
    intro E' _ _ _ F' hF'
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (smoothIntegral_hasFDeriv hF' x).differentiableAt, ?_, ?_⟩
    · exact fun h => False.elim (WithTop.coe_ne_top h)
    · rw [show fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, F' (y,t)) =
        fun y => ∫ t in (0:ℝ)..1, parameterPartial F' (y,t) from
          funext fun y => (smoothIntegral_hasFDeriv hF' y).fderiv]
      exact ih _ (parameterPartial_smooth hF')
end Integration

theorem variableIntegral_smooth {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ x in (0:ℝ)..p.2, F (p.1,x)) := by
  let G := fun q : (ℝ × ℝ) × ℝ => F (q.1.1,q.1.2*q.2)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.mul contDiff_snd))
  have HE : (fun p : ℝ × ℝ => ∫ x in (0:ℝ)..p.2, F (p.1,x)) =
      fun p => p.2 * ∫ x in (0:ℝ)..1, G (p,x) := by
    funext p
    have H := intervalIntegral.smul_integral_comp_mul_left
      (f:=fun x => F (p.1,x)) (a:=0) (b:=1) p.2
    simpa [G,smul_eq_mul] using H.symm
  rw [HE]
  exact contDiff_snd.mul (smoothIntegral hG)
#print axioms variableIntegral_smooth
