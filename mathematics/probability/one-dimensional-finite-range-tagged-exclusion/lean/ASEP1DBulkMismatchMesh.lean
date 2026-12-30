import ASEP1DBulkMismatchRealTime
import ASEPFiniteRangeMarkedRegularizedDoubleGrid
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkMismatch_regularizedBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(s t:NNReal) (hst:s≤t) (x:Site) (V:Finset Site) (hsmall:(8*(∑i∈D,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      {a|asepFiniteRangeMarkedJointRegularization D a t∈bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a s)}≤
      ENNReal.ofReal (((8*(∑i∈D,p i))*((t:ℝ)-(s:ℝ)))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
  have H:=bulkMismatch_realTimeBound D ρ hρ hρ1 p hp s t hst x V hsmall
  apply le_trans _ H
  apply measure_mono_ae
  filter_upwards [asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp t] with a hs ht
  intro ha
  change asepFiniteRangeMarkedJointRegularization D a t∈bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a s) at ha
  rwa [hs,ht] at ha

def bulkMismatch_meshEvent (D:Finset Site) (N n:ℕ) (x:Site) (V:Finset Site):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋃k:Fin (N*n),{a|asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n (k+1))∈
    bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n k))}

theorem bulkMismatch_meshBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(N n:ℕ) (x:Site) (V:Finset Site) (hn:0<n) (hsmall:(8*(∑i∈D,p i))/(n:ℝ)≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (bulkMismatch_meshEvent D N n x V)≤
      ENNReal.ofReal ((N:ℝ)*(8*(∑i∈D,p i))^2/(n:ℝ)*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>hp _)
  unfold bulkMismatch_meshEvent
  calc
    _≤∑k:Fin (N*n), μ {a|asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n (k+1))∈
      bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedMeshTime n k))}:=measure_iUnion_fintype_le μ _
    _≤∑_:Fin (N*n),ENNReal.ofReal ((C/(n:ℝ))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=bulkMismatch_regularizedBound D ρ hρ hρ1 p hp (actualPalmMarkedMeshTime n k) (actualPalmMarkedMeshTime n (k+1))
        (actualPalmMarkedMeshTimeMono n (Nat.le_succ _)) x V
      rw [actualPalmMarkedMeshTimeStep n k hn] at H
      have he:C*(1/(n:ℝ))=C/(n:ℝ):=by ring
      exact (H (by simpa [C,he] using hsmall)).trans_eq (by rw [←he])
    _=_:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      change (N:ℝ)*(n:ℝ)*((C/(n:ℝ))^2*actualPalmMarkedTaylorTailConstant (insert x V).card)=(N:ℝ)*C^2/(n:ℝ)*actualPalmMarkedTaylorTailConstant (insert x V).card
      have h:(n:ℝ)≠0:=by positivity
      field_simp


#print axioms bulkMismatch_regularizedBound
#print axioms bulkMismatch_meshBound
end
end ASEP1D
