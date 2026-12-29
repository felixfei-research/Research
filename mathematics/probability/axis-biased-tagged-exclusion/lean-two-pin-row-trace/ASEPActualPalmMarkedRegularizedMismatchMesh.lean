import ASEPActualPalmMarkedRealTimeJumpMismatch
import ASEPActualPalmMarkedRegularizedDoubleGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRegularizedJumpMismatchBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑j:Fin 4,p j) (s t:NNReal) (hst:s≤t) (i:Fin 4) (x:Site) (hsmall:(16*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      {a|actualPalmMarkedJointRegularization a t∈actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a s)}≤
      ENNReal.ofReal (2*((16*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ)))^2):=by
  have H:=actualPalmMarkedRealTimeJumpMismatchBound ρ hρ hρ1 p hp s t hst i x hsmall
  apply le_trans _ H
  apply measure_mono_ae
  filter_upwards [actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos s,actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos t] with a hs ht
  intro ha
  change actualPalmMarkedJointRegularization a t∈actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a s) at ha
  rwa [hs,ht] at ha

def actualPalmMarkedMismatchMeshEvent (N n:ℕ) (i:Fin 4) (x:Site):Set ActualPalmMarkedRealTimePath:=
  ⋃k:Fin (N*n),{a|actualPalmMarkedJointRegularization a (actualPalmMarkedMeshTime n (k+1))∈
    actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a (actualPalmMarkedMeshTime n k))}

theorem actualPalmMarkedMismatchMeshBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑j:Fin 4,p j) (N n:ℕ) (i:Fin 4) (x:Site) (hn:0<n) (hsmall:(16*(∑i:Fin 4,p i))/(n:ℝ)≤1/2):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp (actualPalmMarkedMismatchMeshEvent N n i x)≤
      ENNReal.ofReal (2*(N:ℝ)*(16*(∑i:Fin 4,p i))^2/(n:ℝ)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let C:=16*(∑i:Fin 4,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>hp _)
  unfold actualPalmMarkedMismatchMeshEvent
  calc
    _≤∑k:Fin (N*n), μ {a|actualPalmMarkedJointRegularization a (actualPalmMarkedMeshTime n (k+1))∈
      actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a (actualPalmMarkedMeshTime n k))}:=measure_iUnion_fintype_le μ _
    _≤∑_:Fin (N*n),ENNReal.ofReal (2*(C/(n:ℝ))^2):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=actualPalmMarkedRegularizedJumpMismatchBound ρ hρ hρ1 p hp hpos (actualPalmMarkedMeshTime n k) (actualPalmMarkedMeshTime n (k+1))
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

#print axioms actualPalmMarkedRegularizedJumpMismatchBound
#print axioms actualPalmMarkedMismatchMeshBound
end
end ASEPTwoPin
