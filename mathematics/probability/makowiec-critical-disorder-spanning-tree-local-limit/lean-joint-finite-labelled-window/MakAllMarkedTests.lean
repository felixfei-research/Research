import MakJointTests

open MeasureTheory Filter Finset
open scoped Topology
namespace MakWindow
variable {Ω E : Type*} [Fintype E] [DecidableEq E] [m : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

def ones (σ : E→Bool) : Finset E := univ.filter (fun i => σ i = true)
def zeros (σ : E→Bool) : Finset E := univ.filter (fun i => σ i = false)

theorem exact_mark_vector (g : Ω→E→Bool) (σ : E→Bool) (ω : Ω) :
    (includes g (ones σ) ω ∧ absent g (zeros σ) ω) ↔ g ω=σ := by
  constructor
  · intro h
    funext i
    cases hs : σ i with
    | false => exact h.2 i (by simp [zeros,hs])
    | true => exact h.1 i (by simp [ones,hs])
  · intro h
    constructor <;> intro i hi <;> rw [h] <;> simpa [ones,zeros] using hi

/-- All bounded joint tests on a finite observed window, not just individual
mark marginals. `envTest` is allowed to see the entire unmarked labelled
window; the finite mark pattern is summed exactly. -/
theorem joint_all_marked_tests
    (g : ℕ → Ω → E → Bool) (g₀ : Ω → E → Bool)
    (envTest : ℕ → (E→Bool) → Ω → ℝ) (envTest₀ : (E→Bool) → Ω → ℝ)
    (hI : ∀ n σ, Integrable (fun ω => envTest n σ ω *
      oneIf (includes (g n) (ones σ) ω ∧ absent (g n) (zeros σ) ω)) μ)
    (hI₀ : ∀ σ, Integrable (fun ω => envTest₀ σ ω *
      oneIf (includes g₀ (ones σ) ω ∧ absent g₀ (zeros σ) ω)) μ)
    (hp : ∀ σ, Tendsto (fun n => ∫ ω, envTest n σ ω *
      oneIf (includes (g n) (ones σ) ω ∧ absent (g n) (zeros σ) ω) ∂μ)
        atTop (𝓝 (∫ ω, envTest₀ σ ω *
      oneIf (includes g₀ (ones σ) ω ∧ absent g₀ (zeros σ) ω) ∂μ))) :
    Tendsto (fun n => ∫ ω, envTest n (g n ω) ω ∂μ) atTop
      (𝓝 (∫ ω,envTest₀ (g₀ ω) ω ∂μ)) := by
  classical
  have hex (marks : Ω → E → Bool) (test : (E→Bool) → Ω → ℝ) (ω : Ω) :
      test (marks ω) ω = ∑ σ : E→Bool, test σ ω *
        oneIf (includes marks (ones σ) ω ∧ absent marks (zeros σ) ω) := by
    simp_rw [exact_mark_vector,oneIf,mul_ite,mul_one,mul_zero]
    simp
  simp_rw [fun n ω => hex (g n) (envTest n) ω, hex g₀ envTest₀]
  simp_rw [integral_finset_sum _ (fun σ _ => hI _ σ),
    integral_finset_sum _ (fun σ _ => hI₀ σ)]
  exact tendsto_finset_sum _ (fun σ _ => hp σ)
end MakWindow
