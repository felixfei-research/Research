import LiebActualSlackWeightedNumerators

/-! Positive-slack strong derivative numerator limits now follow from
the actual physical root graphs, including the minimum switching
interface and zero-node constraints, rather than hypothetical
convergence of independent numerator inputs. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_slack_weighted_numerators_strong_ae
    (r s : ℕ→ActualPhysicalRootApprox d) (r0 s0 : ActualPhysicalRootApprox d)
    (δ : ℕ→ℝ) (δ0 ε : ℝ) (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x)
    (hr0 : ∀ x,0≤r0.f x) (hs0 : ∀ x,0≤s0.f x)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s n).f x) atTop (𝓝 (s0.f x))) (j : J)
    (hR : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,((s n).df j x-s0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualWeightedThetaJet (δ n) (r n) (s n) j x-actualWeightedThetaJet δ0 r0 s0 j x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x,(actualWeightedHJet (δ n) (r n) (s n) j x-actualWeightedHJet δ0 r0 s0 j x)^2) atTop (𝓝 0) := by
  let M n := actualPhysicalMinJet (r n) (s n) j
  let M0 := actualPhysicalMinJet r0 s0 j
  have hM n : MemLp (M n) 2 := actual_physical_min_jet_mem (r n) (s n) j
  have hM0 : MemLp M0 2 := actual_physical_min_jet_mem r0 s0 j
  have hMS := actual_physical_min_jet_strong_ae r s r0 s0 j hPoint hR hS
  have hLocal : ∀ᵐ x ∂volume,r0.f x = 0 → r0.df j x = 0 ∧ M0 x = 0 := by
    filter_upwards [actual_physical_root_jet_locality r0 j,actual_physical_min_jet_nodes r0 s0 hr0 hs0 j] with x hx hy hz
    refine ⟨hx hz,hy ?_⟩
    rw [hz,min_eq_left (hs0 x)]
  have h := actual_weighted_theta_L2_continuity volume (fun n=>(r n).f) (fun n=>(s n).f) r0.f s0.f δ δ0
    (fun n=>(r n).df j) M (r0.df j) M0 hr hs hr0 hs0 hPoint hLocal hδ
    (fun n=>(r n).fMeasure) (fun n=>(s n).fMeasure) r0.fMeasure s0.fMeasure
    (fun n=>((r n).dfMem j).aestronglyMeasurable) (r0.dfMem j).aestronglyMeasurable
    (fun n=>(hM n).aestronglyMeasurable) hM0.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((r n).dfMem j).aestronglyMeasurable).mp ((r n).dfMem j))
    ((memLp_two_iff_integrable_sq_norm (r0.dfMem j).aestronglyMeasurable).mp (r0.dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hM n).aestronglyMeasurable).mp (hM n))
    ((memLp_two_iff_integrable_sq_norm hM0.aestronglyMeasurable).mp hM0)
    (fun n=>(memLp_two_iff_integrable_sq_norm (((r n).dfMem j).sub (r0.dfMem j)).aestronglyMeasurable).mp (((r n).dfMem j).sub (r0.dfMem j)))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hM n).sub hM0).aestronglyMeasurable).mp ((hM n).sub hM0))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hR) (by simpa only [Real.norm_eq_abs,sq_abs] using hMS)
  let D n := actualWeightedThetaJet (δ n) (r n) (s n) j
  let D0 := actualWeightedThetaJet δ0 r0 s0 j
  have hD : Tendsto (fun n=>∫ x,(D n x-D0 x)^2) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul,D,D0,M,M0,actualWeightedThetaJet] using h
  refine ⟨hD,?_⟩
  have hd n := (actual_weighted_slack_jet_data (δ n) (r n) (s n) (hε.trans_le (hδbd n).1) (hδbd n).2 (hr n) (hs n) j).2.1
  have hd0 := (actual_weighted_slack_jet_data δ0 r0 s0 (hε.trans_le hδ0bd.1) hδ0bd.2 hr0 hs0 j).2.1
  have ht := actual_weighted_h_positive_L2_continuity volume (fun n=>(r n).f) (fun n=>(s n).f) r0.f s0.f δ δ0 ε
    hε hδ hδbd hδ0bd hr hs hr0 hs0 (fun n=>(r n).fMeasure) (fun n=>(s n).fMeasure) r0.fMeasure s0.fMeasure hPoint D D0
    (fun n=>(hd n).aestronglyMeasurable) hd0.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm (hd n).aestronglyMeasurable).mp (hd n))
    ((memLp_two_iff_integrable_sq_norm hd0.aestronglyMeasurable).mp hd0)
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hd n).sub hd0).aestronglyMeasurable).mp ((hd n).sub hd0))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hD)
    (actual_weighted_theta_jet_nodes δ0 r0 s0 hr0 hs0 j)
  simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul,actualWeightedHJet,D,D0] using ht

#print axioms actual_slack_weighted_numerators_strong_ae
end LiebFiniteSpinSewing
