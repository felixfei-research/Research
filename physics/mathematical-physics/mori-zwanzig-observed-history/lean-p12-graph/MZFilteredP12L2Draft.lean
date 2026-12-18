import MZFilteredL2ResponseDraft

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
theorem p12_actual_line_responses_bound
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
    (f W : L2)
    (hw : ∀ᵐ ξ : ℝ ∂volume, W ξ = hzWeight s ξ • (MZVectorLine.FourierL2 f) ξ) :
    ∃ r r' : L2,
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 r) ξ =
        (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 r') ξ =
        (filteredMatrix (actualG V K (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) ∧
      ‖r'-r‖ ≤ p12Coefficient a ρ ε s * ‖W‖ := by
  let Fourier := MZVectorLine.FourierL2 (I:=I)
  obtain ⟨r,hr⟩ := filtered_l2_response_exists U J hU hUc hUs hU0 a ρ ha hρ f
  obtain ⟨r',hr'⟩ := filtered_l2_response_exists V K hV hVc hVs hV0 a ρ ha hρ f
  refine ⟨r,r',hr,hr',?_⟩
  apply p12_weighted_stability_of_transfer (actualG U J) (actualG V K) a ρ ε s ha hρ hε hs hs'
    (actualG_right_invertible U J hU hUc hUs hU0) (actualG_right_invertible V K hV hVc hVs hV0)
    (actualG_strong_real U J hU hUc hUs hU0) (actualG_strong_real V K hV hVc hVs hV0) _ f r r' W hw
  · have hd : Fourier (r'-r) = Fourier r' - Fourier r := Fourier.map_sub _ _
    have he := Lp.coeFn_sub (Fourier r') (Fourier r)
    filter_upwards [he,hr,hr'] with ξ h h1 h2
    change Fourier (r'-r) ξ = _
    rw [hd,h]
    change Fourier r' ξ - Fourier r ξ = _
    rw [h1,h2]
    let z := linePoint a ξ
    change _ = (filteredMatrix (actualG V K z) z ρ-filteredMatrix (actualG U J z) z ρ).toEuclideanLin (Fourier f ξ)
    simp only [map_sub, LinearMap.sub_apply]; rfl
  · intro z hz
    have hp : 0<z.re := hz.symm ▸ ha
    simpa only [hz] using actualG_comparison U J V K hU hV hUc hVc ε hε hall z hp

#print axioms p12_actual_line_responses_bound
end MZResidue
