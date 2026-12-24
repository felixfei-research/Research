import LiebActualSlackEnergy

/-! True continuity of the original root-based slack energy, including
density nodes; the weighted loss is continuous even though its ratio
need not converge there. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_root_loss_jet_strong (r t : ℕ→ActualPhysicalRootApprox d)
    (r0 t0 : ActualPhysicalRootApprox d)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,((t n).f x-t0.f x)^2) atTop (𝓝 0))
    (j:J) (hJ : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualRootLossJet (r n) (t n) j x-actualRootLossJet r0 t0 j x)^2) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r t r0 t0 hR hT ns hns
  let ix n := ns (ms n)
  have hi : Tendsto ix atTop atTop := hns.comp hms
  refine ⟨ms,?_⟩
  have h := actual_slack_loss_weighted_continuity volume (fun n=>(r (ix n)).f) (fun n=>(t (ix n)).f) r0.f t0.f
    (fun n=>(r (ix n)).df j) (r0.df j) (fun n=>hr (ix n)) (fun n=>ht (ix n)) hr0 ht0
    (fun n=>(r (ix n)).fMeasure) (fun n=>(t (ix n)).fMeasure) r0.fMeasure t0.fMeasure hPt
    (actual_physical_root_jet_locality r0 j)
    (fun n=>((r (ix n)).dfMem j).aestronglyMeasurable) (r0.dfMem j).aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((r (ix n)).dfMem j).aestronglyMeasurable).mp ((r (ix n)).dfMem j))
    ((memLp_two_iff_integrable_sq_norm (r0.dfMem j).aestronglyMeasurable).mp (r0.dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm (((r (ix n)).dfMem j).sub (r0.dfMem j)).aestronglyMeasurable).mp (((r (ix n)).dfMem j).sub (r0.dfMem j)))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hJ.comp hi)
  simpa only [Function.comp_apply,ix,actualRootLossJet,smul_eq_mul,Real.norm_eq_abs,sq_abs] using h

theorem actual_root_slack_E_joint_continuity (r t : ℕ→ActualPhysicalRootApprox d)
    (r0 t0 : ActualPhysicalRootApprox d)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,((t n).f x-t0.f x)^2) atTop (𝓝 0))
    (hRJ : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTJ : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-t0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>actualRootSlackE (r n) (t n)) atTop (𝓝 (actualRootSlackE r0 t0)) := by
  have hF := actual_scalar_L2_difference_energy_continuity volume (fun n=>(t n).f) (fun n=>(r n).f) t0.f r0.f
    (fun n=>(t n).fMem) (fun n=>(r n).fMem) t0.fMem r0.fMem hT hR
  have hJ (j:J) := actual_scalar_L2_difference_energy_continuity volume (fun n=>(t n).df j) (fun n=>(r n).df j)
    (t0.df j) (r0.df j) (fun n=>(t n).dfMem j) (fun n=>(r n).dfMem j) (t0.dfMem j) (r0.dfMem j) (hTJ j) (hRJ j)
  have hS (j:J) := actual_scalar_squared_energy_continuity volume (fun n=>actualRootLossJet (r n) (t n) j)
    (actualRootLossJet r0 t0 j) (fun n=>actual_root_loss_jet_mem (r n) (t n) (hr n) (ht n) j)
    (actual_root_loss_jet_mem r0 t0 hr0 ht0 j) (actual_root_loss_jet_strong r t r0 t0 hr ht hr0 ht0 hR hT j (hRJ j))
  have h1 : Tendsto (fun n=>actualRootH1DiffSquare (r n) (t n)) atTop (𝓝 (actualRootH1DiffSquare r0 t0)) :=
    hF.add (tendsto_finset_sum (Finset.univ : Finset J) (fun j _=>hJ j))
  have h2 : Tendsto (fun n=>actualRootLossSquare (r n) (t n)) atTop (𝓝 (actualRootLossSquare r0 t0)) :=
    tendsto_finset_sum (Finset.univ : Finset J) (fun j _=>hS j)
  exact ((Real.continuous_sqrt.tendsto _).comp h1).add ((Real.continuous_sqrt.tendsto _).comp h2)

#print axioms actual_root_loss_jet_strong
#print axioms actual_root_slack_E_joint_continuity
end LiebFiniteSpinSewing
