import WassersteinQuarticCompose

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace HermiteGap

def quarticCut (R : ℕ) (x : ℝ) : ℝ :=
  localBump 0 8 (by norm_num) (x / (R+1:ℝ))
def quarticLin (R : ℕ) (x : ℝ) : ℝ := quarticCut R x * x
def quarticQuad (R : ℕ) (x : ℝ) : ℝ := quarticCut R x * hermiteScalar x

theorem quartic_cut_smooth (R : ℕ) : ContDiff ℝ ∞ (quarticCut R) :=
  (localBump 0 8 (by norm_num)).contDiff.comp (by fun_prop)

theorem quartic_cut_one (R : ℕ) {x : ℝ} (hx : |x| < R+1) : quarticCut R x = 1 := by
  apply (localBump 0 8 (by norm_num)).one_of_mem_closedBall
  have dpos : 0 < (R:ℝ)+1 := by positivity
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos dpos]
  change |x| / ((R:ℝ)+1) ≤ 8/4
  rw [div_le_iff₀ dpos]
  linarith

theorem quartic_cut_zero (R : ℕ) {x : ℝ} (hx : (8:ℝ)*(R+1) ≤ |x|) : quarticCut R x = 0 := by
  apply bump_zero_outside 0 8 (by norm_num)
  intro hh
  have h : |x/((R:ℝ)+1)| < 8 := abs_lt.mpr (by simpa using hh)
  have dpos : 0 < (R:ℝ)+1 := by positivity
  rw [abs_div,abs_of_pos dpos, div_lt_iff₀ dpos] at h
  exact not_lt_of_ge hx h

theorem quartic_cut_deriv_one_region (R : ℕ) {x : ℝ} (hx : |x| < R+1) :
    deriv (quarticCut R) x = 0 := by
  have he : quarticCut R =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact quartic_cut_one R hy
  rw [he.deriv_eq, deriv_const]

theorem quartic_cut_bound_uniform : ∃ C≥0, ∀ R x, |quarticCut R x| ≤ 1 ∧ |deriv (quarticCut R) x| ≤ C := by
  let b := localBump 0 8 (by norm_num)
  obtain ⟨C,hC⟩ := (bump_continuousDeriv b).bounded_above_of_compact_support b.hasCompactSupport.deriv
  let D := max C 0
  refine ⟨D,le_max_right _ _,?_⟩
  intro R x
  have d (t : ℝ) : |deriv (b : ℝ→ℝ) t| ≤ D := (hC t).trans (le_max_left _ _)
  constructor
  · simpa [quarticCut,b,abs_of_nonneg b.nonneg] using (b.le_one (x := x / ((R:ℝ)+1)))
  · have hh := (((b.contDiff : ContDiff ℝ 1 b).differentiable le_rfl _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const ((R:ℝ)+1))
    change |deriv (fun x => b (x/((R:ℝ)+1))) x| ≤ D
    rw [show deriv (fun x => b (x/((R:ℝ)+1))) x = _ from hh.deriv]
    simp only [id,one_div,abs_mul,abs_inv,abs_of_pos (show 0 < (R:ℝ)+1 by positivity)]
    have I : ((R:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) R])
    exact (mul_le_mul_of_nonneg_left I (abs_nonneg _)).trans (by simpa using d (x / ((R:ℝ)+1)))

end HermiteGap
