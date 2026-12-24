import LiebActualUnregularizedAllSlotGraph

/-! Actual all-slot U-alpha supported Dirichlet graphs and joint strong continuity in their actual Cartesian weak jets for positive limiting slack. -/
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

theorem actual_all_slot_joint_Dirichlet_graph
    (Ω : Set (Fin (N+1)→E)) (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported Ω (F n)) (hF0dom : ActualConfigDirichletSupported Ω F0)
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
    ∃ U : ℕ→ActualPhysicalConfigApprox N d V,∃ U0 : ActualPhysicalConfigApprox N d V,
      (∀ n,ActualConfigDirichletSupported Ω (U n) ∧
        (U n).value=actualPhysicalWeightedProduct (actualSlackPhysicalFactors (δ n) (r n) (t n) α) (F n) ∧
        (U n).jet=actualPhysicalWeightedProductJet (r n).f (actualSlackPhysicalFactors (δ n) (r n) (t n) α)
          (actualSlackPhysicalNumerators (δ n) (r n) (t n) α) (F n)) ∧
      (ActualConfigDirichletSupported Ω U0 ∧
        U0.value=actualPhysicalWeightedProduct (actualSlackPhysicalFactors δ0 r0 t0 α) F0 ∧
        U0.jet=actualPhysicalWeightedProductJet r0.f (actualSlackPhysicalFactors δ0 r0 t0 α)
          (actualSlackPhysicalNumerators δ0 r0 t0 α) F0) ∧
      Tendsto (fun n=>∫ x,‖(U n).value x-U0.value x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖(U n).jet i x-U0.jet i x‖^2) atTop (𝓝 0) := by
  choose U hUv hUj hUdom using fun n=>actual_unregularized_all_slot_graph Ω (F n) (hFdom n) (r n) (t n) (hr n) (ht n)
    (hR n) sgn hs (hLaw n) (δ n) (hε.trans_le (hδbd n).1) (hδbd n).2 α
  obtain ⟨U0,hU0v,hU0j,hU0dom⟩ := actual_unregularized_all_slot_graph Ω F0 hF0dom r0 t0 hr0 ht0 hR0
    sgn hs hLaw0 δ0 (hε.trans_le hδ0bd.1) hδ0bd.2 α
  have h := actual_slack_physical_product_joint_strong F F0 r t r0 t0 δ δ0 ε hε hδ hδbd hδ0bd hr ht hr0 ht0
      hRf hTf hR hR0 hF hFj hRj hTj sgn hs hLaw hLaw0 α
  exact ⟨U,U0,fun n=>⟨hUdom n,hUv n,hUj n⟩,⟨hU0dom,hU0v,hU0j⟩,
    by simpa only [hUv,hU0v] using h.1,fun i=>by simpa only [hUj,hU0j] using h.2 i⟩

#print axioms actual_all_slot_joint_Dirichlet_graph
end LiebFiniteSpinSewing
