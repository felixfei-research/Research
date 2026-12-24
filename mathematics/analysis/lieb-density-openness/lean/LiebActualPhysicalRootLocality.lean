import LiebActualPhysicalLatticeFillerMain

/-! Cartesian weak root jets vanish a.e. on the actual zero set:
use genuine line splitting, strong slice subsequence and the
Sobolev zero-set chain rule. In particular no hidden derivative
mass remains when a localized root cell has zero L2 mass. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)

theorem actual_physical_root_jet_locality (F : ActualPhysicalRootApprox d) (j : Fin (d+1)) :
    ∀ᵐ x ∂volume,F.f x=0→F.df j x=0 := by
  let e := actualRetainedCoordinateSplit j
  let μ := (volume : Measure Z).prod (volume : Measure ℝ)
  have hp := actualRetainedCoordinateSplit_measure j
  let u := F.f ∘ e
  let v := F.df j ∘ e
  let A n := F.approx n ∘ e
  let B n := F.approxJet n j ∘ e
  have hu : MemLp u 2 μ := F.fMem.comp_measurePreserving hp
  have hv : MemLp v 2 μ := (F.dfMem j).comp_measurePreserving hp
  have hAm (n) : MemLp (F.approx n) 2 := (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hBm (n) : MemLp (F.approxJet n j) 2 := (F.approxJetContinuous n j).memLp_of_hasCompactSupport (F.approxJetCompact n j)
  have hA (n) : MemLp (A n) 2 μ := (hAm n).comp_measurePreserving hp
  have hB (n) : MemLp (B n) 2 μ := (hBm n).comp_measurePreserving hp
  have hS : Tendsto (fun n=>∫ p,‖A n p-u p‖^2 ∂μ) atTop (𝓝 0) := by
    apply F.approxStrong.congr'
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs,sq_abs,A,u,Function.comp_apply] using
      (hp.integral_comp e.measurableEmbedding (fun x=>(F.approx n x-F.f x)^2)).symm
  have hSd : Tendsto (fun n=>∫ p,‖B n p-v p‖^2 ∂μ) atTop (𝓝 0) := by
    apply (F.approxJetStrong j).congr'
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs,sq_abs,B,v,Function.comp_apply] using
      (hp.integral_comp e.measurableEmbedding (fun x=>(F.approxJet n j x-F.df j x)^2)).symm
  obtain ⟨ns,hns,hAe⟩ := actual_product_strong_two_jet_slice_subsequence (volume : Measure Z) (volume : Measure ℝ)
    A B u v hA hB hu hv hS hSd
  have hSide : ∀ᵐ z ∂volume,∀ᵐ t ∂volume,u (z,t)=0→v (z,t)=0 := by
    filter_upwards [hAe] with z hz
    obtain ⟨huz,hvz,hAz,hBz,hSz,hSdz⟩ := hz
    have hDer (n t) : HasDerivAt (fun s=>A (ns n) (z,s)) (B (ns n) (z,t)) t := by
      simp only [A,B,Function.comp_apply,e,actualRetainedCoordinateSplit_apply]
      exact F.approxDerivative (ns n) j z t
    exact actual_Hilbert_Sobolev_approximation_locality_general _ _ _ _ hAz huz hBz hvz hDer hSz hSdz
  have hae := actual_ae_product_zero_implication (volume : Measure Z) (volume : Measure ℝ) u v hu.aemeasurable hv.aemeasurable hSide
  have h := (hp.symm e).quasiMeasurePreserving.ae hae
  simpa only [u,v,Function.comp_apply,e.apply_symm_apply] using h

theorem actual_physical_root_zero_mass_jet (F : ActualPhysicalRootApprox d)
    (h0 : (∫ x,(F.f x)^2)=0) :
    F.f=ᵐ[volume] 0 ∧ ∀ j,F.df j=ᵐ[volume] 0 := by
  have hI := (memLp_two_iff_integrable_sq F.fMem.aestronglyMeasurable).mp F.fMem
  have hAe := (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (F.f x)) hI).mp h0
  have hf : F.f=ᵐ[volume] 0 := by
    filter_upwards [hAe] with x hx
    change (F.f x)^2=0 at hx
    change F.f x=0
    nlinarith
  refine ⟨hf,fun j=>?_⟩
  filter_upwards [hf,actual_physical_root_jet_locality F j] with x hx hj
  exact hj hx

#print axioms actual_physical_root_jet_locality
#print axioms actual_physical_root_zero_mass_jet
end LiebFiniteSpinSewing
