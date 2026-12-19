import Mathlib.Data.Nat.Pairing
import MakMomentDeletionBudget
import MakActualCutBond
import MakRandomRootLoopless
open Filter MeasureTheory
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer (Network)
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The original, uncut annealed vertex resolvent after both deletion
limits. The physical deletion budgets are expressed as actual incident
conductances and separately bounded by the long-cost and degree moments.
No tightness of the true resolvent is supplied. -/
theorem annealed_uncut_root_resolvent {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀] [Countable V₀] [Countable E₀]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (N : ∀ n,Ω→Network (V n) (E n)) (N₀ : Ω→Network V₀ E₀)
    (o : ∀ n,Ω→V n) (o₀ : Ω→V₀)
    (P : ∀ r D n, Ω→E n→Prop) (P₀ : ℕ→ℕ→Ω→E₀→Prop)
    {ε : ℝ} (hε : 0<ε)
    (hm : ∀ n,AEStronglyMeasurable (fun ω => rootDiagonal (N n ω) ε (o n ω)) μ)
    (hm₀ : AEStronglyMeasurable (fun ω => rootDiagonal (N₀ ω) ε (o₀ ω)) μ)
    (hmc : ∀ r D n,AEStronglyMeasurable (fun ω => rootDiagonal
       (subNetwork (N n ω) (P r D n ω)) ε (o n ω)) μ)
    (hmc₀ : ∀ r D,AEStronglyMeasurable (fun ω => rootDiagonal
       (subNetwork (N₀ ω) (P₀ r D ω)) ε (o₀ ω)) μ)
    (hChart : ∀ r D,∀ᵐ ω ∂μ,Tendsto (fun n => rootDiagonal
      (subNetwork (N n ω) (P r D n ω)) ε (o n ω)) atTop
      (𝓝 (rootDiagonal (subNetwork (N₀ ω) (P₀ r D ω)) ε (o₀ ω))))
    (hMTP : ∀ r D n,(∫⁻ ω,∑' j, actualDeletedVertexMass (N n) (P r D n) ε ω (o n ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass (N n) (P r D n) ε ω i (o n ω) ∂μ)
    (hMTP₀ : ∀ r D,(∫⁻ ω,∑' j, actualDeletedVertexMass N₀ (P₀ r D) ε ω (o₀ ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass N₀ (P₀ r D) ε ω i (o₀ ω) ∂μ)
    (L A : ℕ→ℝ) (hL : ∀ r,0≤L r) (hA : ∀ r,0≤A r) (hL0 : Tendsto L atTop (𝓝 0))
    (hCost : ∀ r D,0<D → ∀ᶠ n in atTop,
      (∫⁻ ω,∑' f : {f // ¬P r D n ω f},
        (if (N n ω).head f.val=(N n ω).tail f.val then 0 else
          ENNReal.ofReal ((2/ε^2)*(N n ω).conductance f.val)) *
          endpointShare ((N n ω).head f.val) ((N n ω).tail f.val) (o n ω) ∂μ) ≤
      ENNReal.ofReal ((2/ε^2)*(L r+2*(A r/(D:ℝ)))))
    (hCost₀ : ∀ r D,0<D → (∫⁻ ω,∑' f : {f // ¬P₀ r D ω f},
        (if (N₀ ω).head f.val=(N₀ ω).tail f.val then 0 else
          ENNReal.ofReal ((2/ε^2)*(N₀ ω).conductance f.val)) *
          endpointShare ((N₀ ω).head f.val) ((N₀ ω).tail f.val) (o₀ ω) ∂μ) ≤
      ENNReal.ofReal ((2/ε^2)*(L r+2*(A r/(D:ℝ))))) :
    Tendsto (fun n => ∫ ω,rootDiagonal (N n ω) ε (o n ω) ∂μ)
      atTop (𝓝 (∫ ω,rootDiagonal (N₀ ω) ε (o₀ ω) ∂μ)) := by
  let F (k : ℕ×ℕ) n := ∫ ω,rootDiagonal (subNetwork (N n ω) (P k.1 k.2 n ω)) ε (o n ω) ∂μ
  let F₀ (k : ℕ×ℕ) := ∫ ω,rootDiagonal (subNetwork (N₀ ω) (P₀ k.1 k.2 ω)) ε (o₀ ω) ∂μ
  apply tendsto_of_two_deletion_errors (truncated := fun k => F (Nat.unpair k)) (limTruncated := fun k => F₀ (Nat.unpair k))
  · intro k
    let k := Nat.unpair k
    exact root_cutoff_expectation_of_chart μ N N₀ (P k.1 k.2) (P₀ k.1 k.2) o o₀ hε
      (hmc k.1 k.2) (hChart k.1 k.2)
  · intro δ hδ
    obtain ⟨r,_,D,_,h₀,hn⟩ := long_then_degree_budget_zero _ _ (by positivity) L A hL hA hL0 hCost hCost₀ 0 δ hδ
    refine ⟨Nat.pair r D,?_,?_⟩
    · simp only [Nat.unpair_pair]
      exact actual_expected_abs_deletion_loopless_budget μ o₀ N₀ (P₀ r D) hε
        hm₀ (hmc₀ r D) (hMTP₀ r D) δ hδ.le h₀
    · simp only [Nat.unpair_pair]
      filter_upwards [hn] with n hh
      rw [abs_sub_comm]
      exact actual_expected_abs_deletion_loopless_budget μ (o n) (N n) (P r D n) hε
        (hm n) (hmc r D n) (hMTP r D n) δ hδ.le hh

end MakWindow
