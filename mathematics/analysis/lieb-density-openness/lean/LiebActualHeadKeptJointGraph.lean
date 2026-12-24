import LiebActualCanonicalResidualJoint

/-! Every literal head-kept graph jointly continuous at positive
slack; unlike the diagonal case, the limit uses the same actual
positive-slack factors of the limiting data. -/
set_option maxHeartbeats 2000000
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
local notation "Q" => (Fin N→Fin 2)

theorem actual_head_kept_joint_graphs (Ω : Set E) (hΩ : IsOpen Ω)
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (F n))
    (hF0dom : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F0)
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
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b) :
    ∃ w : ℕ→Q→I→X→V,∃ w0 : Q→I→X→V,
      let U n := actualPhysicalHeadKeptComponent (δ n) (r n).f (t n).f (F n).value
      let U0 := actualPhysicalHeadKeptComponent δ0 r0.f t0.f F0.value
      (∀ n β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (U n β) (w n β)) ∧
      (∀ β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (U0 β) (w0 β)) ∧
      (∀ β,Tendsto (fun n=>∫ x,‖U n β x-U0 β x‖^2) atTop (𝓝 0)) ∧
      ∀ β i,Tendsto (fun n=>∫ x,‖w n β i x-w0 β i x‖^2) atTop (𝓝 0) := by
  choose U U0 hU hU0 hUv hUj using fun β=>actual_all_slot_joint_Dirichlet_graph
    (actualPhysicalProductDomain N Ω) F F0 hFdom hF0dom r t r0 t0 δ δ0 ε hε hδ hδbd hδ0bd
    hr ht hr0 ht0 hRf hTf hR hR0 hF hFj hRj hTj sgn hs hLaw hLaw0 (actualHeadWord β)
  let v n := actualPhysicalHeadKeptComponent (δ n) (r n).f (t n).f (F n).value
  let v0 := actualPhysicalHeadKeptComponent δ0 r0.f t0.f F0.value
  have he n β : (U β n).value=v n β :=
    (hU β n).2.1.trans (actual_head_kept_word_value _ _ _ _ _)
  have he0 β : (U0 β).value=v0 β :=
    (hU0 β).2.1.trans (actual_head_kept_word_value _ _ _ _ _)
  refine ⟨fun n β=>(U β n).jet,fun β=>(U0 β).jet,?_,?_,?_,?_⟩
  · intro n β
    apply (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
    exact ⟨U β n,he n β,rfl,(hU β n).1⟩
  · intro β
    apply (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
    exact ⟨U0 β,he0 β,rfl,(hU0 β).1⟩
  · intro β
    simpa only [he,he0,v,v0] using hUv β
  · exact hUj
#print axioms actual_head_kept_joint_graphs
end LiebFiniteSpinSewing
