import LiebActualSlackDiagonalGraph

/-! The literal b graph and its scaled mass/gradient limits are
obtained directly from true root data, with the exact E and radius of
the manuscript. No E-size or closeness hypothesis is separately assumed. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_slack_diagonal_constructed_B_graph (Ω : Set X) (r t : ℕ→ActualPhysicalRootApprox d)
    (r0 : ActualPhysicalRootApprox d)
    (hRS : ∀ n,ActualRootDirichletSupported Ω (r n) ∧ ActualRootDirichletSupported Ω (t n))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hOff : ∀ n,¬((r n).f=ᵐ[volume] (t n).f))
    (M : ℝ) (hM : 0≤M) (hMass : ∀ n,(∫ x,((t n).f x)^2)=M)
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-r0.f x)^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-r0.df j x)^2) atTop (𝓝 0)) :
    ∃ B : ℕ→ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (B n) ∧
        (B n).f=(fun x=>slackB (actualRootSlackDelta (r n) (t n)) ((r n).f x) ((t n).f x)) ∧
        (B n).df=actualBGraphJet (actualRootSlackDelta (r n) (t n)) (r n) (t n)) ∧
      (∀ n,(∫ x,((B n).f x)^2)≤(M+2*Real.sqrt M)*actualRootSlackE (r n) (t n)) ∧
      Tendsto (fun n=>(∫ x,((B n).f x)^2)/(actualRootSlackRadius (r n) (t n))^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∑ j,∫ x,((B n).df j x)^2) atTop (𝓝 0) := by
  have hE := actual_root_slack_diagonal_scalars r t r0 hr ht hr0 hRf hTf hRj hTj hOff
  obtain ⟨B,hB,hBv,hBj,hBmass,hBgrad⟩ := actual_constructed_B_diagonal Ω r t r0
    (fun n=>(hRS n).1) (fun n=>(hRS n).2) hr ht hr0
    (fun n=>actualRootSlackE (r n) (t n)) hE.1 hE.2 M hM hMass
    (fun n=>(actual_root_slack_E_bounds (r n) (t n)).2.2.2.1)
    hRf hTf hRj hTj (fun n j=>(Real.sqrt_le_iff.mp ((actual_root_slack_E_bounds (r n) (t n)).2.2.2.2 j).1).2)
  refine ⟨B,fun n=>⟨hB n,hBv n,hBj n⟩,hBmass,?_,hBgrad⟩
  exact actual_scaled_residual_mass_vanishes (fun n=>actualRootSlackE (r n) (t n))
    (fun n=>∫ x,((B n).f x)^2) (M+2*Real.sqrt M) hE.1 hE.2
    (fun n=>⟨integral_nonneg fun x=>sq_nonneg _,hBmass n⟩)

#print axioms actual_slack_diagonal_constructed_B_graph
end LiebFiniteSpinSewing
