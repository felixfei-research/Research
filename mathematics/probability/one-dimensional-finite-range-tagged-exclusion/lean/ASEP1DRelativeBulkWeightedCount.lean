import ASEP1DOrderAmbientJointMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualRelativeBulkWeightedCount (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (g:NNReal→ℝ):ℝ:=
  if h:(actualRelativeBulkJumpTimes S b w a t).Finite then ∑v∈h.toFinset,if s<v∧v≤t then localLeftValue g v*actualRelativeBulkScore S b w a v else 0 else 0
def actualRelativeBulkWeightedPartition (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (g:NNReal→ℝ) (n:ℕ):ℝ:=
  ∑i∈Finset.range (n+1),g (rankMeshTime s (rankMeshWidth s t n) i)*actualRelativeBulkCount S b w a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshTime s (rankMeshWidth s t n) (i+1))
theorem actualRelativeBulkWeightedPartition_eventuallyExact (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t) (g:NNReal→ℝ)
    (hF1:∀v:NNReal,0<v→∃r,leftConstantAt (actualRelativeBulkRecord S b w a) v r)
    (hF2:∀v:NNReal,∃r:NNReal,v<r∧∀u:NNReal,v≤u→u<r→actualRelativeBulkRecord S b w a u=actualRelativeBulkRecord S b w a v)
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t)
    (hf:∀v,(actualRelativeBulkJumpTimes S b w a v).Finite):
    ∀ᶠn:ℕ in atTop,actualRelativeBulkWeightedPartition S b w a s t g n=actualRelativeBulkWeightedCount S b w a s t g:=by
  let f:=actualRelativeBulkRecord S b w a
  let J:Finset NNReal:=(hf t).toFinset
  have hJ:∀v:NNReal,v∈J↔v≤t∧localHasJump f v:=fun v=>Set.Finite.mem_toFinset (hf t)
  let ψ:=relativeBulkRecordTest S b w
  have H:=weightedPairMesh_eventuallyExact f g s t hst hF1 hF2 hG1 hG2 J hJ ψ (relativeBulkRecordTest_self S b w)
  obtain ⟨δ,hδ,hgap⟩:=finiteJumpSet_minGap J
  filter_upwards [H,rankMeshWidth_small s t hst δ hδ] with n hn hd
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have hstep:∀i∈Finset.range (n+1),actualRelativeBulkCount S b w a (τ i) (τ (i+1))=ψ (f (τ i)) (f (τ (i+1))) :=by
    intro i hi
    have ht':τ (i+1)≤t:=he ▸ hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [actualRelativeBulkCount_larger S b w a (τ i) (τ (i+1)) t ht' (hf (τ (i+1))) (hf t)]
    symm
    apply finiteJumpSet_smallPair f t (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) ht' J hF1 hF2 (fun v hv hj=>(hJ v).mpr ⟨hv,hj⟩) _ ψ (relativeBulkRecordTest_self S b w)
    intro j hj k hk hij hji hik hki
    have hwidth:(τ (i+1):ℝ)-(τ i:ℝ)<δ:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hd
    by_contra he'
    rcases lt_or_gt_of_ne he' with h|h
    · have H:=hgap j hj k hk h
      have H1:(τ i:ℝ)≤(j:ℝ):=NNReal.coe_le_coe.mpr hij.le
      have H2:(k:ℝ)≤(τ (i+1):ℝ):=NNReal.coe_le_coe.mpr hki
      linarith
    · have H:=hgap k hk j hj h
      have H1:(τ i:ℝ)≤(k:ℝ):=NNReal.coe_le_coe.mpr hik.le
      have H2:(j:ℝ)≤(τ (i+1):ℝ):=NNReal.coe_le_coe.mpr hji
      linarith
  unfold actualRelativeBulkWeightedPartition actualRelativeBulkWeightedCount
  rw [dif_pos (hf t)]
  change (∑i∈Finset.range (n+1),g (τ i)*actualRelativeBulkCount S b w a (τ i) (τ (i+1)))=∑v∈J,if s<v∧v≤t then localLeftValue g v*ψ (localLeftValue f v) (f v) else 0
  rw [←hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hstep i hi]
#print axioms actualRelativeBulkWeightedPartition_eventuallyExact
end
end ASEP1D
