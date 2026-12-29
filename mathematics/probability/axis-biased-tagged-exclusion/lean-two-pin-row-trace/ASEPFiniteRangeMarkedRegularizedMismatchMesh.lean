import ASEPFiniteRangeMarkedRealTimeJumpMismatch
import ASEPFiniteRangeMarkedRegularizedDoubleGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRegularizedJumpMismatchBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(s t:NNReal) (hst:s≤t) (i:{z:Site // z∈D}) (x:Site) (hsmall:(16*(∑i∈D,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      {a|asepFiniteRangeMarkedJointRegularization D a t∈asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a s)}≤
      ENNReal.ofReal (2*((16*(∑i∈D,p i))*((t:ℝ)-(s:ℝ)))^2):=by
  have H:=asepFiniteRangeMarkedRealTimeJumpMismatchBound D ρ hρ hρ1 p hp s t hst i x hsmall
  apply le_trans _ H
  apply measure_mono_ae
  filter_upwards [asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp t] with a hs ht
  intro ha
  change asepFiniteRangeMarkedJointRegularization D a t∈asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a s) at ha
  rwa [hs,ht] at ha

def asepFiniteRangeMarkedMismatchMeshEvent (D:Finset Site) (N n:ℕ) (i:{z:Site // z∈D}) (x:Site):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋃k:Fin (N*n),{a|asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n (k+1))∈
    asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n k))}

theorem asepFiniteRangeMarkedMismatchMeshBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(N n:ℕ) (i:{z:Site // z∈D}) (x:Site) (hn:0<n) (hsmall:(16*(∑i∈D,p i))/(n:ℝ)≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedMismatchMeshEvent D N n i x)≤
      ENNReal.ofReal (2*(N:ℝ)*(16*(∑i∈D,p i))^2/(n:ℝ)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>hp _)
  unfold asepFiniteRangeMarkedMismatchMeshEvent
  calc
    _≤∑k:Fin (N*n), μ {a|asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n (k+1))∈
      asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n k))}:=measure_iUnion_fintype_le μ _
    _≤∑_:Fin (N*n),ENNReal.ofReal (2*(C/(n:ℝ))^2):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=asepFiniteRangeMarkedRegularizedJumpMismatchBound D ρ hρ hρ1 p hp (actualPalmMarkedMeshTime n k) (actualPalmMarkedMeshTime n (k+1))
        (actualPalmMarkedMeshTimeMono n (Nat.le_succ _)) i x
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

#print axioms asepFiniteRangeMarkedRegularizedJumpMismatchBound
#print axioms asepFiniteRangeMarkedMismatchMeshBound
end
end ASEPTwoPin
