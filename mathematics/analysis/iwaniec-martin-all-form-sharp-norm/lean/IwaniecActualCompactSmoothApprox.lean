import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Filter Function
open scoped ContDiff SchwartzMap ENNReal Topology
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_compact_smooth_uniform_approx (f : V→E) (hf : Continuous f) (hK : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε > 0, ∃ g : V→E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, ‖f x-g x‖≤ε) ∧ ∀ x, x ∉ closedBall 0 R → f x=0 ∧ g x=0 := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0:V)
  let a := max r 1
  have ha : 0<a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ : ContDiffBump (0:V) := ⟨a,a+1,ha,by linarith⟩
  let R := a+1
  refine ⟨R,by dsimp [R]; linarith,?_⟩
  intro ε hε
  obtain ⟨g,hg,happrox⟩ := (hK.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  let q : V→E := fun x=>φ x • g x
  have hs : ∀ x, f x≠0 → x∈closedBall (0:V) r := fun x hx=>hr (subset_closure hx)
  have hφf : ∀ x, φ x • f x=f x := by
    intro x
    by_cases hz : f x=0
    · simp [hz]
    · have hmem : x∈closedBall (0:V) a := closedBall_subset_closedBall (le_max_left r 1) (hs x hz)
      rw [φ.one_of_mem_closedBall hmem,one_smul]
  have hq : ContDiff ℝ ∞ q := φ.contDiff.smul hg
  have hqK : HasCompactSupport q := φ.hasCompactSupport.smul_right
  refine ⟨q,hq,hqK,?_⟩
  constructor
  · intro x
    have hdiff : f x-q x=φ x • (f x-g x) := by rw [smul_sub,hφf]
    rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    have hnorm : ‖f x-g x‖≤ε := by
      rw [← dist_eq_norm,dist_comm]; exact (happrox x).le
    exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hnorm)
  · intro x hx
    have hx' : ¬ x∈closedBall (0:V) r := fun h => hx (closedBall_subset_closedBall (show r≤R from (le_max_left r 1).trans (by dsimp [R];linarith)) h)
    have hf0 : f x=0 := not_not.mp (fun h=>hx' (hs x h))
    have hφ0 : φ x=0 := φ.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [mem_closedBall] using hx)))
    exact ⟨hf0,by simp [q,hφ0]⟩

#print axioms IwaniecMartin.actual_compact_smooth_uniform_approx
end IwaniecMartin
