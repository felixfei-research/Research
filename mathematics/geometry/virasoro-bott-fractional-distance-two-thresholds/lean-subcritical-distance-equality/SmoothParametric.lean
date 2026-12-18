import VirasoroDistanceEquality

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped Topology ContDiff

def firstPartial (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  fderiv ℝ F q (1,0)

theorem firstPartial_contDiff {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (firstPartial F) := by
  unfold firstPartial
  exact (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem firstPartial_hasDerivAt {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (t x : ℝ) :
    HasDerivAt (fun r => F (r,x)) (firstPartial F (t,x)) t := by
  have HX : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t HX)

theorem integral_firstPartial_hasDerivAt {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (t : ℝ) :
    HasDerivAt (fun r => ∫ x in (0:ℝ)..turn, F (r,x))
      (∫ x in (0:ℝ)..turn, firstPartial F (t,x)) t := by
  let D := firstPartial F
  have hc : Continuous D := (firstPartial_contDiff h).continuous
  have hp : 0 ≤ turn := by unfold turn; positivity
  have hK : IsCompact (Icc (t-1) (t+1) ×ˢ Icc 0 turn) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hK.image hc.norm).bddAbove
  have B (r : ℝ) (hr : r ∈ Metric.ball t 1) (x : ℝ) (hx : x ∈ uIoc 0 turn) :
      ‖D (r,x)‖ ≤ C := by
    rw [Metric.mem_ball,Real.dist_eq, abs_lt] at hr
    refine hC ⟨(r,x),?_,rfl⟩
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      Ioc_subset_Icc_self (by simpa only [uIoc_of_le hp] using hx)⟩
  have Cs (r : ℝ) : Continuous (fun x => F (r,x)) := h.continuous.comp (continuous_const.prodMk continuous_id)
  have Ds (r : ℝ) : Continuous (fun x => D (r,x)) := hc.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := turn) (F := fun r x => F (r,x)) (F' := fun r x => D (r,x))
    (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun r => (Cs r).aestronglyMeasurable)
    ((Cs t).intervalIntegrable _ _)
    (Ds t).aestronglyMeasurable
    (Eventually.of_forall fun x hx r hr => B r hr x hx)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ r _ => firstPartial_hasDerivAt h r x)).2

theorem integral_circle_contDiff {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r => ∫ x in (0:ℝ)..turn, F (r,x)) := by
  rw [contDiff_infty]
  suffices H : ∀ n : ℕ, ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun r => ∫ x in (0:ℝ)..turn, F (r,x)) from fun n => H n F h
  intro n
  induction n with
  | zero =>
    intro F hF
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t =>
      (integral_firstPartial_hasDerivAt hF t).continuousAt))
  | succ n IH =>
    intro F hF
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (integral_firstPartial_hasDerivAt hF t).differentiableAt, ?_, ?_⟩
    · intro H
      exact False.elim (WithTop.coe_ne_top H)
    ·
      have E : deriv (fun r => ∫ x in (0:ℝ)..turn, F (r,x)) =
          (fun r => ∫ x in (0:ℝ)..turn, firstPartial F (r,x)) :=
        funext fun t => (integral_firstPartial_hasDerivAt hF t).deriv
      rw [E]
      exact IH _ (firstPartial_contDiff hF)

#print axioms integral_circle_contDiff
