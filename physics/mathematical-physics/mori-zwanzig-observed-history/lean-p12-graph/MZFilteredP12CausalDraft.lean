import MZFilteredP12L2Draft
import MZFilteredCausalEndpointDraft

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 MeasureTheory.volume

set_option maxHeartbeats 500000 in
theorem p12_causal_filtered_line_responses
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (V : ℝ → H' →L[ℂ] H') (K : E →ₗᵢ[ℂ] H')
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hV : ∀ v, ContinuousOn (fun s => V s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hVc : ∀ s≥0,∀ v, ‖V s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hVs : ∀ t≥0,∀ s≥0,∀ v,V t (V s v)=V (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (hV0 : ∀ v,V 0 v=v)
    (ε a ρ s : ℝ) (hε : 0≤ε) (ha : 0<a) (hρ : 0<ρ) (hs : 0≤s) (hs' : s≤2)
    (hall : ∀ t≥0, ‖actualC V K t-actualC U J t‖≤ε)
    (f W : L2) (hf : Causal f)
    (hw : ∀ᵐ ξ : ℝ ∂volume, W ξ = hzWeight s ξ • (MZVectorLine.FourierL2 f) ξ) :
    ∃ r r' : L2, Causal r ∧ Causal r' ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 r) ξ =
        (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 r') ξ =
        (filteredMatrix (actualG V K (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) ∧
      ‖r'-r‖ ≤ p12Coefficient a ρ ε s * ‖W‖ := by
  obtain ⟨r,r',hr,hr',hbound⟩ := p12_actual_line_responses_bound
    U J V K hU hV hUc hVc hUs hVs hU0 hV0 ε a ρ s hε ha hρ hs hs' hall f W hw
  have h1 := filteredLineMap_unique U J hU hUc hUs hU0 a ρ ha hρ f r hr
  have h2 := filteredLineMap_unique V K hV hVc hVs hV0 a ρ ha hρ f r' hr'
  refine ⟨r,r',?_,?_,hr,hr',hbound⟩
  · rw [h1]
    exact actual_filteredLineMap_causal U J hU hUc hUs hU0 a ρ ha hρ f hf
  · rw [h2]
    exact actual_filteredLineMap_causal V K hV hVc hVs hV0 a ρ ha hρ f hf

#print axioms p12_causal_filtered_line_responses
end MZResidue
