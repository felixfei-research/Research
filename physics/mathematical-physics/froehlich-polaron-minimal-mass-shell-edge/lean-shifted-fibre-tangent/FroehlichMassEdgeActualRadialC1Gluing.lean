/-
Original radial saturation gluing: a small subthreshold derivative yields
a first-order flat deficit, also as a Fréchet statement at each physical
edge momentum. Continuity of the interior derivative then glues C¹.
-/
import FroehlichMassEdgeActualWeakFormEdgeNull
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace FroehlichMassEdgeTangency

private theorem radial_flat_estimate (f : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hCont : Continuous f)
    (hIn : ∀ r, 0 < r → r < p → DifferentiableAt ℝ f r)
    (hSat : ∀ r, p ≤ r → f r = f p)
    (hSlope : Tendsto (deriv f) (𝓝[<] p) (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ r, |r-p| < δ → |f r-f p| ≤ ε*|r-p| := by
  intro ε hε
  obtain ⟨d,hd,hD⟩ := Metric.tendsto_nhdsWithin_nhds.1 hSlope ε hε
  let δ := min d (p/2)
  have hδ : 0 < δ := lt_min_iff.2 ⟨hd,by linarith⟩
  refine ⟨δ,hδ,?_⟩
  intro r hr
  by_cases hlt : r < p
  · have hrδ := hr.trans_le (min_le_right d (p/2))
    rw [abs_of_neg (sub_neg.2 hlt)] at hrδ
    have hr0 : 0 < r := by linarith
    have hDiff : DifferentiableOn ℝ f (Ioo r p) :=
      fun x hx => (hIn x (hr0.trans hx.1) hx.2).differentiableWithinAt
    obtain ⟨c,hc,hcDer⟩ := exists_deriv_eq_slope f hlt hCont.continuousOn hDiff
    have hcδ : dist c p < d := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.2 hc.2)]
      have hrd := hr.trans_le (min_le_left d (p/2))
      rw [abs_of_neg (sub_neg.2 hlt)] at hrd
      linarith only [hc.1,hrd]
    have hSmall : |deriv f c| < ε := by
      simpa only [dist_zero_right,Real.norm_eq_abs] using
        hD (show c ∈ Iio p from hc.2) hcδ
    rw [hcDer,abs_div,abs_of_pos (sub_pos.2 hlt)] at hSmall
    have he := (div_lt_iff₀ (sub_pos.2 hlt)).1 hSmall
    rw [abs_sub_comm (f r) (f p),abs_sub_comm r p,abs_of_pos (sub_pos.2 hlt)]
    exact he.le
  · rw [hSat r (le_of_not_gt hlt),sub_self,abs_zero]
    exact mul_nonneg hε.le (abs_nonneg _)

theorem actual_radial_deficit_little_o (f : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hCont : Continuous f)
    (hIn : ∀ r, 0 < r → r < p → DifferentiableAt ℝ f r)
    (hSat : ∀ r, p ≤ r → f r = f p)
    (hSlope : Tendsto (deriv f) (𝓝[<] p) (𝓝 0)) :
    (fun r => f p-f r) =o[𝓝[<] p] fun r => p-r := by
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hD⟩ := radial_flat_estimate f p hp hCont hIn hSat hSlope ε hε
  have hNear : ∀ᶠ r in 𝓝[<] p, r ∈ Metric.ball p δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)
  refine hNear.mono fun r hr => ?_
  rw [Metric.mem_ball,Real.dist_eq] at hr
  simp only [Real.norm_eq_abs,abs_sub_comm (f p) (f r),abs_sub_comm p r]
  exact hD r hr

theorem actual_edge_momentum_derivative_zero (f : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hCont : Continuous f)
    (hIn : ∀ r, 0 < r → r < p → DifferentiableAt ℝ f r)
    (hSat : ∀ r, p ≤ r → f r = f p)
    (hSlope : Tendsto (deriv f) (𝓝[<] p) (𝓝 0))
    (P : Momentum) (hP : ‖P‖ = p) :
    HasFDerivAt (fun x : Momentum => f ‖x‖) (0 : Momentum →L[ℝ] ℝ) P := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hD⟩ := radial_flat_estimate f p hp hCont hIn hSat hSlope ε hε
  have hNear : ∀ᶠ h in 𝓝 (0:Momentum), h ∈ Metric.ball 0 δ := Metric.ball_mem_nhds 0 hδ
  refine hNear.mono fun h hh => ?_
  rw [Metric.mem_ball,dist_zero_right] at hh
  have h1 : ‖P+h‖ ≤ ‖P‖+‖h‖ := norm_add_le P h
  have h2 := norm_add_le (P+h) (-h)
  rw [show P+h+(-h) = P by abel, norm_neg] at h2
  have hLip : |‖P+h‖-p| ≤ ‖h‖ := by
    rw [← hP]
    exact abs_le.2 ⟨by linarith only [h2],by linarith only [h1]⟩
  simp only [ContinuousLinearMap.zero_apply,sub_zero,Real.norm_eq_abs,hP]
  exact (hD ‖P+h‖ (hLip.trans_lt hh)).trans (mul_le_mul_of_nonneg_left hLip hε.le)

private theorem exterior_momentum_derivative_zero (f : ℝ → ℝ) (p : ℝ)
    (hSat : ∀ r, p ≤ r → f r = f p) (P : Momentum) (hP : p < ‖P‖) :
    HasFDerivAt (fun x : Momentum => f ‖x‖) (0 : Momentum →L[ℝ] ℝ) P := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hOpen : IsOpen {h : Momentum | p < ‖P+h‖} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id).norm
  have hNear : ∀ᶠ h in 𝓝 (0:Momentum), p < ‖P+h‖ :=
    hOpen.mem_nhds (by simpa only [mem_setOf_eq,add_zero] using hP)
  refine hNear.mono fun h hh => ?_
  simp only [hSat _ hh.le,hSat _ hP.le,ContinuousLinearMap.zero_apply,sub_self,norm_zero]
  exact mul_nonneg hε.le (norm_nonneg h)

/-- The actual radial physical mass shell is C¹ once the two dynamical
edge limits are supplied. The exterior derivative is exactly zero. -/
theorem actual_radial_dispersion_global_C1 (f : ℝ → ℝ) (p : ℝ) (hp : 0 < p)
    (hCont : Continuous f)
    (hIn : ∀ r, 0 < r → r < p → DifferentiableAt ℝ f r)
    (hSat : ∀ r, p ≤ r → f r = f p)
    (hSlope : Tendsto (deriv f) (𝓝[<] p) (𝓝 0))
    (hInner : ContDiffOn ℝ 1 (fun x : Momentum => f ‖x‖) (Metric.ball 0 p))
    (hEdge : ∀ P : Momentum, ‖P‖ = p →
      Tendsto (fderiv ℝ (fun x : Momentum => f ‖x‖)) (𝓝[Metric.ball 0 p] P) (𝓝 0)) :
    ContDiff ℝ 1 (fun x : Momentum => f ‖x‖) := by
  let F : Momentum → ℝ := fun x => f ‖x‖
  let S : Set Momentum := Metric.ball 0 p
  have hS : IsOpen S := Metric.isOpen_ball
  have hOutside (P : Momentum) (hn : p ≤ ‖P‖) : HasFDerivAt F (0 : Momentum →L[ℝ] ℝ) P := by
    rcases hn.eq_or_lt with he|hlt
    · exact actual_edge_momentum_derivative_zero f p hp hCont hIn hSat hSlope P he.symm
    · exact exterior_momentum_derivative_zero f p hSat P hlt
  apply contDiff_one_iff_fderiv.2
  refine ⟨?_,?_⟩
  · intro P
    by_cases hP : P ∈ S
    · have hAt := (hInner P hP).contDiffAt (hS.mem_nhds hP)
      exact hAt.differentiableAt (by decide)
    · have hN : p ≤ ‖P‖ := not_lt.1 (by
        simpa only [S,Metric.mem_ball,dist_zero_right] using hP)
      exact (hOutside P hN).differentiableAt
  · apply continuous_iff_continuousAt.2
    intro P
    rcases lt_trichotomy ‖P‖ p with hpIn|hpEq|hpOut
    · have hP : P ∈ S := by simpa only [S,Metric.mem_ball,dist_zero_right] using hpIn
      have hf : ContinuousOn (fderiv ℝ F) S :=
        hInner.continuousOn_fderiv_of_isOpen hS (by decide)
      exact (hf P hP).continuousAt (hS.mem_nhds hP)
    · have hpDer : fderiv ℝ F P = 0 := (hOutside P hpEq.ge).fderiv
      change Tendsto (fderiv ℝ F) (𝓝 P) (𝓝 (fderiv ℝ F P))
      rw [hpDer,← nhdsWithin_univ P,← union_compl_self S,nhdsWithin_union]
      apply tendsto_sup.2
      refine ⟨hEdge P hpEq,?_⟩
      have he : (fun _ : Momentum => (0 : Momentum →L[ℝ] ℝ)) =ᶠ[𝓝[Sᶜ] P] fderiv ℝ F :=
        eventually_mem_nhdsWithin.mono fun X hX => by
          have hN : p ≤ ‖X‖ := not_lt.1 (by
            simpa only [mem_compl_iff,S,Metric.mem_ball,dist_zero_right] using hX)
          exact (hOutside X hN).fderiv.symm
      exact tendsto_const_nhds.congr' he
    · have hpDer : fderiv ℝ F P = 0 := (hOutside P hpOut.le).fderiv
      change Tendsto (fderiv ℝ F) (𝓝 P) (𝓝 (fderiv ℝ F P))
      rw [hpDer]
      have hNear : ∀ᶠ X in 𝓝 P, p < ‖X‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hpOut
      have he : (fun _ : Momentum => (0 : Momentum →L[ℝ] ℝ)) =ᶠ[𝓝 P] fderiv ℝ F :=
        hNear.mono fun X hX => (hOutside X hX.le).fderiv.symm
      exact tendsto_const_nhds.congr' he

end FroehlichMassEdgeTangency

#print axioms FroehlichMassEdgeTangency.actual_radial_deficit_little_o
#print axioms FroehlichMassEdgeTangency.actual_edge_momentum_derivative_zero
#print axioms FroehlichMassEdgeTangency.actual_radial_dispersion_global_C1
