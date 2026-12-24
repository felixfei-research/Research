import LiebActualScalarStrongEnergyBound

/-! Construct b for the original positive slack sequence and derive
all of its diagonal smallness from the actual two scalar input root
graphs. No supplied b graph or b jet convergence remains. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_constructed_B_diagonal (Ω : Set X) (r s : ℕ→ActualPhysicalRootApprox d)
    (r0 : ActualPhysicalRootApprox d)
    (hr : ∀ n,ActualRootDirichletSupported Ω (r n)) (hs : ∀ n,ActualRootDirichletSupported Ω (s n))
    (hr0 : ∀ n x,0≤(r n).f x) (hs0 : ∀ n x,0≤(s n).f x) (h0 : ∀ x,0≤r0.f x)
    (E : ℕ→ℝ) (hE : ∀ n,0<E n) (hEL : Tendsto E atTop (𝓝 0))
    (M : ℝ) (hM : 0≤M) (hMass : ∀ n,(∫ x,((s n).f x)^2)=M)
    (hClose : ∀ n,Real.sqrt (∫ x,((s n).f x-(r n).f x)^2)≤E n)
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,((s n).f x-r0.f x)^2) atTop (𝓝 0))
    (hRG : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hSG : ∀ j,Tendsto (fun n=>∫ x,((s n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hRS : ∀ n j,(∫ x,((s n).df j x-(r n).df j x)^2)≤(E n)^2) :
    ∃ B : ℕ→ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (B n)) ∧
      (∀ n,(B n).f=(fun x=>slackB (min (1/2) (Real.sqrt (E n))) ((r n).f x) ((s n).f x))) ∧
      (∀ n,(B n).df=actualBGraphJet (min (1/2) (Real.sqrt (E n))) (r n) (s n)) ∧
      (∀ n,(∫ x,((B n).f x)^2)≤(M+2*Real.sqrt M)*E n) ∧
      Tendsto (fun n=>∑ j,∫ x,((B n).df j x)^2) atTop (𝓝 0) := by
  let δ n := min (1/2:ℝ) (Real.sqrt (E n))
  have hδ n : 0<δ n := lt_min (by norm_num) (Real.sqrt_pos.mpr (hE n))
  have hδ1 n : δ n≤1 := (min_le_left _ _).trans (by norm_num)
  choose B hB hBf hBg using fun n=>actual_slack_B_root_Dirichlet_graph Ω (r n) (s n) (hr n) (hs n) (hr0 n) (hs0 n) (δ n) (hδ n) (hδ1 n)
  refine ⟨B,hB,hBf,hBg,?_,?_⟩
  · intro n
    rw [hBf n]
    exact actual_slack_mass_rate_from_E volume (r n).f (s n).f (E n) M (hE n).le hM
      (hr0 n) (hs0 n) (r n).fMeasure (s n).fMeasure (r n).fMem (s n).fMem (hMass n) (hClose n)
  · have hj (j : J) : Tendsto (fun n=>∫ x,((B n).df j x)^2) atTop (𝓝 0) := by
      obtain ⟨C,hCB⟩ := actual_scalar_strong_energy_bound volume (fun n=>(s n).df j) (r0.df j)
        (fun n=>(s n).dfMem j) (r0.dfMem j) (hSG j)
      exact actual_B_graph_gradient_diagonal_strong r s r0 E hE hEL hr0 hs0 h0 hR hS B hBg j (hRG j) C hCB (fun n=>hRS n j)
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.univ : Finset J) (fun j _=>hj j)
#print axioms actual_constructed_B_diagonal
end LiebFiniteSpinSewing
