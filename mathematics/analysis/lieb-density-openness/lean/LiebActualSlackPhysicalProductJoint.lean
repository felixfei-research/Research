import LiebActualSlackPhysicalProductStrong

/-! Derive the pointwise subsequence hypotheses from true strong scalar root values, giving the literal U-alpha value and candidate jet joint strong continuity from graph inputs. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

theorem actual_slack_physical_product_joint_strong
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 t0 : ActualPhysicalRootApprox d)
    (δ : ℕ→ℝ) (δ0 ε : ℝ) (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hTf : Tendsto (fun n=>∫ x,((t n).f x-t0.f x)^2) atTop (𝓝 0))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-t0.df j x)^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b)
    (α : J→Fin 2) :
    let a n := actualSlackPhysicalFactors (δ n) (r n) (t n) α
    let a0 := actualSlackPhysicalFactors δ0 r0 t0 α
    let D n := actualSlackPhysicalNumerators (δ n) (r n) (t n) α
    let D0 := actualSlackPhysicalNumerators δ0 r0 t0 α
    Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProduct (a n) (F n) x-
      actualPhysicalWeightedProduct a0 F0 x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProductJet (r n).f (a n) (D n) (F n) i x-
      actualPhysicalWeightedProductJet r0.f a0 D0 F0 i x‖^2) atTop (𝓝 0) := by
  dsimp only
  constructor
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r t r0 t0 hRf hTf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_slack_physical_product_strong_ae (fun n=>F (ix n)) F0 (fun n=>r (ix n)) (fun n=>t (ix n)) r0 t0
      (fun n=>δ (ix n)) δ0 ε hε (hδ.comp hi) (fun n=>hδbd (ix n)) hδ0bd
      (fun n=>hr (ix n)) (fun n=>ht (ix n)) hr0 ht0 hPt (fun n=>hR (ix n)) hR0
      (hF.comp hi) (fun i=>(hFj i).comp hi) (fun j=>(hRj j).comp hi) (fun j=>(hTj j).comp hi) sgn hs
      (fun n=>hLaw (ix n)) hLaw0 α
    exact h.1
  · intro i
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r t r0 t0 hRf hTf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_slack_physical_product_strong_ae (fun n=>F (ix n)) F0 (fun n=>r (ix n)) (fun n=>t (ix n)) r0 t0
      (fun n=>δ (ix n)) δ0 ε hε (hδ.comp hi) (fun n=>hδbd (ix n)) hδ0bd
      (fun n=>hr (ix n)) (fun n=>ht (ix n)) hr0 ht0 hPt (fun n=>hR (ix n)) hR0
      (hF.comp hi) (fun i=>(hFj i).comp hi) (fun j=>(hRj j).comp hi) (fun j=>(hTj j).comp hi) sgn hs
      (fun n=>hLaw (ix n)) hLaw0 α
    exact h.2 i

#print axioms actual_slack_physical_product_joint_strong
end LiebFiniteSpinSewing
