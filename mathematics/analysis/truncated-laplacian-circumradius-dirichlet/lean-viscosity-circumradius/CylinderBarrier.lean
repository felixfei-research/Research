import PositiveBarrier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
/-- A lower test on the full axial-transverse chart; the transverse
    penalty is included explicitly, and contributes no axial curvature. -/
def CylinderLowerTest {E : Type*} [NormedAddCommGroup E]
    (a b ε μ : ℝ) (u : ℝ × E → ℝ) : Prop :=
  ∀ t ∈ Ioo a b, ∀ y ∈ Metric.ball (0 : E) ε,
    ∀ (g : ℝ → ℝ) (P : ℝ),
      g t * Real.exp (-P * ‖y‖^2) = u (t,y) →
      (∀ᶠ z in 𝓝 (t,y), g z.1 * Real.exp (-P * ‖z.2‖^2) ≤ u z) →
      ContDiff ℝ 2 g →
      deriv (deriv g) t * Real.exp (-P * ‖y‖^2) + μ * u (t,y) ≤ 0

theorem cylinder_positive_barrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b ε μ P : ℝ}
    (hab : a < b) (he : 0 < ε) (hμ : 0 ≤ μ) (hP : 0 ≤ P)
    {u : ℝ × E → ℝ} {w : ℝ → ℝ}
    (hu : LowerSemicontinuousOn u (Icc a b ×ˢ Metric.closedBall 0 ε))
    (hpos : ∀ z ∈ Icc a b ×ˢ Metric.closedBall 0 ε, 0 < u z)
    (hwC : ContDiff ℝ 2 w) (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hwp : ∀ t ∈ Icc a b, 0 < w t)
    (ha : ∀ y ∈ Metric.closedBall (0:E) ε, w a ≤ u (a,y))
    (hb : ∀ y ∈ Metric.closedBall (0:E) ε, w b ≤ u (b,y))
    (hwall : ∀ z ∈ Icc a b ×ˢ Metric.closedBall (0:E) ε, ε ≤ ‖z.2‖ →
      w z.1 * Real.exp (-P * ‖z.2‖^2) ≤ u z)
    (hstrict : ∀ t ∈ Ioo a b, 0 < deriv (deriv w) t + μ * w t)
    (hvis : CylinderLowerTest a b ε μ u) :
    ∀ t ∈ Icc a b, w t ≤ u (t,0) := by
  intro t ht
  by_contra! hf
  let K : Set (ℝ × E) := Icc a b ×ˢ Metric.closedBall 0 ε
  let W : ℝ × E → ℝ := fun z => w z.1 * Real.exp (-P * ‖z.2‖^2)
  have hW : Continuous W :=
    (hw.continuous.comp continuous_fst).mul
      ((continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).rexp)
  have hwpos : ∀ z ∈ K, 0 < W z := fun z hz => mul_pos (hwp _ hz.1) (Real.exp_pos _)
  have hzero : (t,(0:E)) ∈ K := ⟨ht,Metric.mem_closedBall_self he.le⟩
  obtain ⟨z,hz,hmin⟩ := lsc_attains_min_of_bounded_below
    (isCompact_Icc.prod (isCompact_closedBall (0:E) ε))
    (isClosed_Icc.prod Metric.isClosed_closedBall) ⟨_,hzero⟩
    (lsc_div_positive hu hW.continuousOn hwpos)
    (l := 0) (fun z hz => (div_pos (hpos z hz) (hwpos z hz)).le)
  let c := u z / W z
  have hc : 0 < c := div_pos (hpos z hz) (hwpos z hz)
  have hc1 : c < 1 := (hmin _ hzero).trans_lt ((div_lt_one (hwpos _ hzero)).2 (by simpa [W] using hf))
  have hless : u z < W z := (div_lt_one (hwpos z hz)).1 hc1
  have hle : W z ≤ w z.1 := by
    apply mul_le_of_le_one_right (hwp _ hz.1).le
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hP (sq_nonneg ‖z.2‖)])
  have hzi : z.1 ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hz.1.1 ?_,lt_of_le_of_ne hz.1.2 ?_⟩
    · intro h
      have h' := ha z.2 hz.2
      rw [h] at h'
      exact (not_le_of_gt hless) (hle.trans h')
    · intro h
      have h' := hb z.2 hz.2
      rw [← h] at h'
      exact (not_le_of_gt hless) (hle.trans h')
  have hzy : z.2 ∈ Metric.ball (0:E) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! h
    exact (not_le_of_gt hless) (hwall z hz h)
  have hzN : K ∈ 𝓝 z := by
    apply Filter.mem_of_superset
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds (show z ∈ Ioo a b ×ˢ Metric.ball (0:E) ε from ⟨hzi,hzy⟩))
    exact Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have heq : c * W z = u z := div_mul_cancel₀ _ (hwpos z hz).ne'
  have heq' : (c*w z.1) * Real.exp (-P*‖z.2‖^2) = u z := by
    rw [mul_assoc]; exact heq
  have hev : ∀ᶠ p in 𝓝 z, (c*w p.1) * Real.exp (-P*‖p.2‖^2) ≤ u p := by
    filter_upwards [hzN] with p hp
    rw [mul_assoc]
    exact (le_div_iff₀ (hwpos p hp)).1 (hmin p hp)
  have hd : deriv (fun t => c * w t) = fun t => c * deriv w t := by
    funext x
    exact ((hw x).hasDerivAt.const_mul c).deriv
  have hh := hvis z.1 hzi z.2 hzy (fun t => c*w t) P heq' hev (contDiff_const.mul hwC)
  rw [hd, ((hw' z.1).hasDerivAt.const_mul c).deriv, ← heq'] at hh
  have hp := mul_pos (mul_pos hc (Real.exp_pos (-P*‖z.2‖^2))) (hstrict z.1 hzi)
  have hcancel : (c * deriv (deriv w) z.1) * Real.exp (-P*‖z.2‖^2) +
      μ * (c*w z.1 * Real.exp (-P*‖z.2‖^2)) =
      (c * Real.exp (-P*‖z.2‖^2)) * (deriv (deriv w) z.1 + μ*w z.1) := by ring
  exact (not_le_of_gt hp) (hcancel ▸ hh)
end TruncatedCircumradius
