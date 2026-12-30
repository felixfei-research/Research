import ASEP1DTwoSidedGapLaw
import ASEPFiniteRangeMarkedStationaryCountMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def meanJump (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=∑z∈S,(z:ℝ)*p z
def taggedVelocity (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ):ℝ:=(1-ρ)*meanJump S p
theorem embeddedMean (S:Finset ℤ) (p:ℤ→ℝ):
    (∑i:{z:Site//z∈embeddedSupport S},(i.val.1:ℝ)*embeddedRate p i.val)=meanJump S p:=by
  unfold meanJump
  rw [Finset.sum_coe_sort (embeddedSupport S) (fun z:Site=>(z.1:ℝ)*embeddedRate p z)]
  rw [embeddedSupport,Finset.sum_map]
  exact Finset.sum_congr rfl (fun z _=>by simp [lineEmbedding,lineSite,embeddedRate])
theorem tagPosition_realCountSum (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    (tagPosition S a t:ℝ)=∑i:{z:Site//z∈embeddedSupport S},(i.val.1:ℝ)*(asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a t i:ℝ):=by
  unfold tagPosition tagPositionCount
  push_cast
  rfl
theorem actualTagPositionMean (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    (∫a,(tagPosition S a t:ℝ) ∂pathLaw S ρ hρ hρ1 p hp)=(t:ℝ)*taggedVelocity S ρ p:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
  simp_rw [tagPosition_realCountSum]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
    have hmean (i:{z:Site//z∈D}):(∫a,(asepFiniteRangeMarkedCountRegularization D a t i:ℝ) ∂μ)=(t:ℝ)*(q i*(1-ρ)):=by
      have h:=asepFiniteRangeMarkedCountIncrementMean D (embeddedSupport_nonzero S hS) ρ hρ hρ1 q (embeddedRate_nonneg p hp) i 0 t
      rw [zero_add] at h
      have hzero:∀ᵐa ∂μ,asepFiniteRangeMarkedCountRegularization D a 0=(0:ASEPFiniteRangeCountRegister D):=asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
      have he: (fun a=> (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a 0 i:ℝ))=ᵐ[μ] fun a=>(asepFiniteRangeMarkedCountRegularization D a t i:ℝ):=by
        filter_upwards [hzero] with a ha
        rw [ha];simp
      change (∫a,(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a 0 i:ℝ) ∂μ)=(t:ℝ)*(q i*(1-ρ)) at h
      rwa [integral_congr_ae he] at h
    change (∑i:{z:Site//z∈D},(i.val.1:ℝ)*(∫a,(asepFiniteRangeMarkedCountRegularization D a t i:ℝ) ∂μ))=_
    simp_rw [hmean]
    unfold taggedVelocity
    rw [←embeddedMean S p]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold q;ring
  · intro i _
    exact (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 q (embeddedRate_nonneg p hp) i t).const_mul _
#print axioms embeddedMean
#print axioms tagPosition_realCountSum
#print axioms actualTagPositionMean
end
end ASEP1D
