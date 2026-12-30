import ASEP1DAmbientCylinderPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem realFiniteJumpSum (f:NNReal→ℝ) (s t:NNReal) (hst:s≤t) (J:Finset NNReal)
    (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J):
    f t-f s=∑v∈J,if s<v∧v≤t then f v-localLeftValue f v else 0:=by
  obtain ⟨n,hn⟩:=(finiteJumpSet_mesh_pair_eventually f s t hst J hL hR hJ (fun x y:ℝ=>y-x) (fun x=>sub_self x)).exists
  rw [←hn]
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  change f t-f s=∑i∈Finset.range (n+1),(f (τ (i+1))-f (τ i))
  rw [Finset.sum_range_sub (fun i=>f (τ i)) (n+1),he,h0]
def actualAmbientCylinderJumpTimes (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):Set NNReal:=
  {v|v≤t∧localHasJump (actualAmbientCylinder S F a) v}
theorem actualAmbientCylinderJumpTimes_finiteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,(actualAmbientCylinderJumpTimes S F a t).Finite:=by
  filter_upwards [actualAmbientCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF] with a hreg
  intro t
  exact localJumps_finite _ (fun v hv=>by obtain ⟨l,hl,h⟩:=hreg.1 v hv;exact ⟨l,hl,_,h⟩) hreg.2 t
theorem actualAmbientCylinderJumpSumAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→∀hf:(actualAmbientCylinderJumpTimes S F a t).Finite,
      actualAmbientCylinder S F a t-actualAmbientCylinder S F a s=
        ∑v∈hf.toFinset,if s<v∧v≤t then actualAmbientCylinder S F a v-ambientCylinderBefore S F a v else 0:=by
  filter_upwards [actualAmbientCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF] with a hreg
  intro s t hst hf
  rw [realFiniteJumpSum _ s t hst hf.toFinset (fun v hv=>⟨_,hreg.1 v hv⟩) hreg.2 (fun v hv h=>(Set.Finite.mem_toFinset hf).mpr ⟨hv,h⟩)]
  apply Finset.sum_congr rfl
  intro v hv;split_ifs with h
  · rw [localLeftValue_eq _ _ (hreg.1 v (pos_of_gt h.1))]
  · rfl
#print axioms realFiniteJumpSum
#print axioms actualAmbientCylinderJumpTimes_finiteAE
#print axioms actualAmbientCylinderJumpSumAE
end
end ASEP1D
