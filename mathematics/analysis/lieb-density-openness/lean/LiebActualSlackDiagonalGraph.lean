import LiebActualSlackDiagonalProductStrong

/-! The actual all-slot U-alpha Dirichlet graph has the manuscript
strong diagonal limit for the actual E-defined vanishing slack. The
finite-spin graph and density/position-spin exchange law are explicit.
Only off-diagonal inputs need use the formula; true diagonal inputs
use the original graph or zero. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

theorem actual_slack_diagonal_products_strong
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (hE : ∀ n,0<actualRootSlackE (r n) (t n))
    (hElim : Tendsto (fun n=>actualRootSlackE (r n) (t n)) atTop (𝓝 0))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-r0.f x)^2) atTop (𝓝 0))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b)
    (α : J→Fin 2) :
    let a n := actualSlackPhysicalFactors (actualRootSlackDelta (r n) (t n)) (r n) (t n) α
    let D n := actualSlackPhysicalNumerators (actualRootSlackDelta (r n) (t n)) (r n) (t n) α
    Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProduct (a n) (F n) x-actualDiagonalWord α • F0.value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProductJet (r n).f (a n) (D n) (F n) i x-
      actualDiagonalWord α • F0.jet i x‖^2) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r t r0 r0 hRf hTf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_slack_diagonal_products_strong_ae (fun n=>F (ix n)) F0 (fun n=>r (ix n)) (fun n=>t (ix n)) r0
      (fun n=>hE (ix n)) (hElim.comp hi) (fun n=>hr (ix n)) (fun n=>ht (ix n)) hr0 hPt (fun n=>hR (ix n)) hR0
      (hF.comp hi) (fun i=>(hFj i).comp hi) sgn hs (fun n=>hLaw (ix n)) hLaw0 α
    simpa only [Function.comp_apply,ix] using h.1
  · intro i
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r t r0 r0 hRf hTf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_slack_diagonal_products_strong_ae (fun n=>F (ix n)) F0 (fun n=>r (ix n)) (fun n=>t (ix n)) r0
      (fun n=>hE (ix n)) (hElim.comp hi) (fun n=>hr (ix n)) (fun n=>ht (ix n)) hr0 hPt (fun n=>hR (ix n)) hR0
      (hF.comp hi) (fun i=>(hFj i).comp hi) sgn hs (fun n=>hLaw (ix n)) hLaw0 α
    simpa only [Function.comp_apply,ix] using h.2 i

theorem actual_slack_diagonal_all_slot_Dirichlet_graph
    (Ω : Set X) (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported Ω (F n))
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (hOff : ∀ n,¬((r n).f=ᵐ[volume] (t n).f))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-r0.f x)^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b)
    (α : J→Fin 2) :
    ∃ U : ℕ→ActualPhysicalConfigApprox N d V,
      (∀ n,ActualConfigDirichletSupported Ω (U n) ∧
        (U n).value=actualPhysicalWeightedProduct (actualSlackPhysicalFactors (actualRootSlackDelta (r n) (t n)) (r n) (t n) α) (F n) ∧
        (U n).jet=actualPhysicalWeightedProductJet (r n).f (actualSlackPhysicalFactors (actualRootSlackDelta (r n) (t n)) (r n) (t n) α)
          (actualSlackPhysicalNumerators (actualRootSlackDelta (r n) (t n)) (r n) (t n) α) (F n)) ∧
      Tendsto (fun n=>∫ x,‖(U n).value x-actualDiagonalWord α • F0.value x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖(U n).jet i x-actualDiagonalWord α • F0.jet i x‖^2) atTop (𝓝 0) := by
  have hE := actual_root_slack_diagonal_scalars r t r0 hr ht hr0 hRf hTf hRj hTj hOff
  have hδ n : 0<actualRootSlackDelta (r n) (t n) ∧ actualRootSlackDelta (r n) (t n)≤1 := by
    have h := (actual_slack_scale_rates (fun n=>actualRootSlackE (r n) (t n)) hE.1 hE.2).1 n
    exact ⟨h.1,h.2.1.trans (by norm_num)⟩
  choose U hUv hUj hUdom using fun n=>actual_unregularized_all_slot_graph Ω (F n) (hFdom n) (r n) (t n) (hr n) (ht n)
    (hR n) sgn hs (hLaw n) (actualRootSlackDelta (r n) (t n)) (hδ n).1 (hδ n).2 α
  have h := actual_slack_diagonal_products_strong F F0 r t r0 hE.1 hE.2 hr ht hr0 hRf hTf hR hR0 hF hFj sgn hs hLaw hLaw0 α
  exact ⟨U,fun n=>⟨hUdom n,hUv n,hUj n⟩,by simpa only [hUv] using h.1,fun i=>by simpa only [hUj] using h.2 i⟩

#print axioms actual_slack_diagonal_products_strong
#print axioms actual_slack_diagonal_all_slot_Dirichlet_graph
end LiebFiniteSpinSewing
