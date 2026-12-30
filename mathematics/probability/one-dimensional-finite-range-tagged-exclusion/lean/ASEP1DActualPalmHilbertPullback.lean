import ASEP1DMarkedCylinderDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
abbrev LineL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):=Lp ℝ 2 (palmMeasure ρ hρ hρ1)
abbrev LinePathL2 (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):=Lp ℝ 2 (pathLaw S ρ hρ hρ1 p hp)
def markedPalmPullback (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    LineL2 ρ hρ hρ1→ₗᵢ[ℝ]LinePathL2 S ρ hρ hρ1 p hp:=
  Lp.compMeasurePreservingₗᵢ ℝ (fun a=>envAt S a t) ⟨envAt_measurable S t,envAt_stationary S hS ρ hρ hρ1 p hp t⟩
def ambientPalmPullback (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (t:NNReal):
    LineL2 ρ hρ hρ1→ₗᵢ[ℝ]LinePathL2 S ρ hρ hρ1 p hp:=
  Lp.compMeasurePreservingₗᵢ ℝ (actualAmbientOrderEnvAdapted S t) ⟨(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl,
    actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos t⟩
def pullbackPairOperator {H K:Type*} [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]
    (P Q:H→ₗᵢ[ℝ]K):H→L[ℝ]H:=
  (ContinuousLinearMap.adjoint P.toContinuousLinearMap).comp Q.toContinuousLinearMap
theorem pullbackPairOperator_pair {H K:Type*} [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]
    (P Q:H→ₗᵢ[ℝ]K) (f g:H):
    inner ℝ f (pullbackPairOperator P Q g)=inner ℝ (P f) (Q g):=by
  unfold pullbackPairOperator
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl
theorem pullbackPairOperator_contraction {H K:Type*} [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]
    (P Q:H→ₗᵢ[ℝ]K) (f:H):
    ‖pullbackPairOperator P Q f‖≤‖f‖:=by
  by_cases h:f=0
  · rw [h,map_zero,norm_zero]
  · haveI:Nontrivial H:=⟨⟨f,0,h⟩⟩
    have hP:‖P.toContinuousLinearMap‖=1:=P.norm_toContinuousLinearMap
    unfold pullbackPairOperator
    rw [ContinuousLinearMap.comp_apply]
    apply ((ContinuousLinearMap.adjoint P.toContinuousLinearMap).le_opNorm _).trans
    rw [ContinuousLinearMap.adjoint.norm_map,hP,one_mul]
    exact le_of_eq (Q.norm_map f)
#print axioms markedPalmPullback
#print axioms ambientPalmPullback
#print axioms pullbackPairOperator_pair
#print axioms pullbackPairOperator_contraction
end
end ASEP1D
