import LiebActualSlackDiagonalBGraph

/-! Literal manuscript tail word with a kept head is the same physical
all-slot binary product already verified. The global zero word is
exactly the tail zero word, so its full gradient has the correct limit. -/
set_option maxHeartbeats 1800000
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

def actualHeadWord (β : Q) : J→Fin 2 := Fin.cons 0 β

theorem actual_head_kept_word_value (δ : ℝ) (r t : ActualPhysicalRootApprox d)
    (F : ActualPhysicalConfigApprox N d V) (β : Q) :
    actualPhysicalWeightedProduct (actualSlackPhysicalFactors δ r t (actualHeadWord β)) F =
      actualPhysicalHeadKeptComponent δ r.f t.f F.value β := by
  funext x
  unfold actualPhysicalWeightedProduct actualPhysicalFiniteFactor actualPhysicalHeadKeptComponent
  simp [actualSlackPhysicalFactors,actualHeadWord,actualPhysicalSlackFactor,Fin.prod_univ_succ]

theorem actual_head_word_diagonal (β : Q) :
    actualDiagonalWord (actualHeadWord β)=if β=(fun _=>0) then 1 else 0 := by
  have he : actualHeadWord β=(fun _=>0) ↔ β=(fun _=>0) := by
    constructor
    · intro h
      funext j
      have hx := congrFun h j.succ
      simpa [actualHeadWord] using hx
    · intro h
      funext j
      refine Fin.cases ?_ (fun i=>?_) j
      · simp [actualHeadWord]
      · simp [actualHeadWord,h]
  simp [actualDiagonalWord,he]

theorem actual_head_kept_diagonal_graphs
    (Ω : Set E) (hΩ : IsOpen Ω) (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (F n))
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
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b) :
    ∃ w : ℕ→Q→I→X→V,
      let U n := actualPhysicalHeadKeptComponent (actualRootSlackDelta (r n) (t n)) (r n).f (t n).f (F n).value
      (∀ n β,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (U n β) (w n β)) ∧
      (∀ β,Tendsto (fun n=>∫ x,‖U n β x-(if β=(fun _=>0) then (1:ℝ) else 0) • F0.value x‖^2) atTop (𝓝 0)) ∧
      ∀ β i,Tendsto (fun n=>∫ x,‖w n β i x-(if β=(fun _=>0) then (1:ℝ) else 0) • F0.jet i x‖^2) atTop (𝓝 0) := by
  choose U hU hUv hUj using fun β=>actual_slack_diagonal_all_slot_Dirichlet_graph
    (actualPhysicalProductDomain N Ω) F F0 hFdom r t r0 hOff hr ht hr0 hRf hTf hRj hTj
    hR hR0 hF hFj sgn hs hLaw hLaw0 (actualHeadWord β)
  let v n := actualPhysicalHeadKeptComponent (actualRootSlackDelta (r n) (t n)) (r n).f (t n).f (F n).value
  have he n β : (U β n).value=v n β :=
    (hU β n).2.1.trans (actual_head_kept_word_value _ _ _ _ _)
  refine ⟨fun n β=>(U β n).jet,?_,?_,?_⟩
  · intro n β
    apply (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp
    exact ⟨U β n,he n β,rfl,(hU β n).1⟩
  · intro β
    simpa only [he,actual_head_word_diagonal,v] using hUv β
  · intro β i
    simpa only [actual_head_word_diagonal] using hUj β i

#print axioms actual_head_kept_word_value
#print axioms actual_head_word_diagonal
#print axioms actual_head_kept_diagonal_graphs
end LiebFiniteSpinSewing
