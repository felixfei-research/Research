import ASEP1DFinitePairMeshExact
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualRelativeBulkJumpTimes (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):Set NNReal:=
  {v|v≤t∧localHasJump (actualRelativeBulkRecord S b w a) v}
def actualRelativeBulkCount (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  if h:(actualRelativeBulkJumpTimes S b w a t).Finite then ∑v∈h.toFinset,if s<v∧v≤t then relativeBulkRecordTest S b w (localLeftValue (actualRelativeBulkRecord S b w a) v) (actualRelativeBulkRecord S b w a v) else 0 else 0
theorem actualRelativeBulkJumpTimes_finiteAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,(actualRelativeBulkJumpTimes S b w a t).Finite:=by
  filter_upwards [actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b w] with a ha
  intro T
  exact localJumps_finite _ (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=ha.1 t ht;exact ⟨l,hl,b,hb⟩) ha.2 T
theorem actualRelativeBulkCount_mesh_eventuallyExact (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (b w:ℤ) (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,relativeBulkMeshSum S b w s t n a=actualRelativeBulkCount S b w a s t:=by
  filter_upwards [actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b w,actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b w] with a ha hf
  let f:=actualRelativeBulkRecord S b w a
  let J:Finset NNReal:=(hf t).toFinset
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have H:=finiteJumpSet_mesh_pair_eventually f s t hst J ha.1 ha.2 hJ (relativeBulkRecordTest S b w) (relativeBulkRecordTest_self S b w)
  filter_upwards [H] with n hn
  unfold relativeBulkMeshSum actualRelativeBulkCount
  rw [dif_pos (hf t),←hn]
  apply Finset.sum_congr rfl
  intro i hi
  unfold actualRelativeBulkStep f actualRelativeBulkRecord
  rw [rankMeshTime_succ,relativeBulkRecordTest_exact]
#print axioms actualRelativeBulkJumpTimes_finiteAE
#print axioms actualRelativeBulkCount_mesh_eventuallyExact
end
end ASEP1D
