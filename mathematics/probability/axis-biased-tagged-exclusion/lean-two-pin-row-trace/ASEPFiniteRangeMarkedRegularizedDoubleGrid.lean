import ASEPFiniteRangeMarkedRealTimeDoubleCount
import ASEPActualPalmMarkedRegularizedDoubleGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRegularizedDoubleCountBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t) (hsmall:(16*(∑i∈D,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      {a|asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a s)+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t)}≤
      ENNReal.ofReal (2*((16*(∑i∈D,p i))*((t:ℝ)-(s:ℝ)))^2):=by
  have H:=asepFiniteRangeMarkedRealTimeDoubleCountBound D ρ hρ hρ1 p hp s t hst hsmall
  apply le_trans _ H
  apply measure_mono_ae
  filter_upwards [asepFiniteRangeMarkedCountRegularizationModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedCountRegularizationModification D ρ hρ hρ1 p hp t] with a hs ht
  intro ha
  change asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a s)+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t) at ha
  rwa [hs,ht] at ha

def asepFiniteRangeMarkedDoubleMeshEvent (D:Finset Site) (N n:ℕ):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋃k:Fin (N*n),{a|asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n k))+2≤
    asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n (k+1)))}

theorem asepFiniteRangeMarkedDoubleMeshBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (N n:ℕ) (hn:0<n) (hsmall:(16*(∑i∈D,p i))/(n:ℝ)≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedDoubleMeshEvent D N n)≤
      ENNReal.ofReal (2*(N:ℝ)*(16*(∑i∈D,p i))^2/(n:ℝ)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>hp _)
  unfold asepFiniteRangeMarkedDoubleMeshEvent
  calc
    _≤∑k:Fin (N*n), μ {a|asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n k))+2≤
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n (k+1)))}:=measure_iUnion_fintype_le μ _
    _≤∑_:Fin (N*n),ENNReal.ofReal (2*(C/(n:ℝ))^2):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=asepFiniteRangeMarkedRegularizedDoubleCountBound D ρ hρ hρ1 p hp (actualPalmMarkedMeshTime n k) (actualPalmMarkedMeshTime n (k+1))
        (actualPalmMarkedMeshTimeMono n (Nat.le_succ _))
      rw [actualPalmMarkedMeshTimeStep n k hn] at H
      have he:C*(1/(n:ℝ))=C/(n:ℝ):=by ring
      exact (H (by simpa [C,he] using hsmall)).trans_eq (by rw [←he])
    _=_:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      change (N:ℝ)*(n:ℝ)*(2*(C/(n:ℝ))^2)=2*(N:ℝ)*C^2/(n:ℝ)
      have h:(n:ℝ)≠0:=by positivity
      field_simp

#print axioms asepFiniteRangeMarkedRegularizedDoubleCountBound
#print axioms asepFiniteRangeMarkedDoubleMeshBound
end
end ASEPTwoPin
