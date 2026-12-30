import ASEP1DWeightedPairRecord
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem weightedPairMesh_eventuallyExact {β:Type*} (f:NNReal→β) (g:NNReal→ℝ) (s t:NNReal) (hst:s≤t)
    (hF1:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hF2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t)
    (J:Finset NNReal) (hJ:∀v:NNReal,v∈J↔v≤t∧localHasJump f v)
    (ψ:β→β→ℝ) (hψ:∀x,ψ x x=0):
    ∀ᶠn:ℕ in atTop,
      (∑i∈Finset.range (n+1),g (rankMeshTime s (rankMeshWidth s t n) i)*ψ (f (rankMeshTime s (rankMeshWidth s t n) i)) (f (rankMeshTime s (rankMeshWidth s t n) (i+1))))=
      ∑v∈J,if s<v∧v≤t then localLeftValue g v*ψ (localLeftValue f v) (f v) else 0:=by
  let F:=fun v:NNReal=>(f v,g v)
  let Ψ:=fun x y:β×ℝ=>x.2*ψ x.1 y.1
  have hreg:=localPairRegular f g hF1 hF2 hG1 hG2
  have hf:=localJumps_finite F (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=hreg.1 t ht;exact ⟨l,hl,b,hb⟩) hreg.2 t
  let K:=hf.toFinset
  have hK:∀v:NNReal,v∈K↔v≤t∧localHasJump F v:=fun v=>Set.Finite.mem_toFinset hf
  have H:=finiteJumpSet_mesh_pair_eventually F s t hst K hreg.1 hreg.2 (fun v hv hj=>(hK v).mpr ⟨hv,hj⟩) Ψ (fun x=>by simp [Ψ,hψ])
  filter_upwards [H] with n hn
  change (∑i∈Finset.range (n+1),Ψ (F (rankMeshTime s (rankMeshWidth s t n) i)) (F (rankMeshTime s (rankMeshWidth s t n) (i+1))))=_
  rw [hn]
  have he:∀v∈K,(if s<v∧v≤t then Ψ (localLeftValue F v) (F v) else 0)=
      (if s<v∧v≤t then localLeftValue g v*ψ (localLeftValue f v) (f v) else 0):=by
    intro v hv
    split_ifs with hv'
    · rw [show localLeftValue F v=(localLeftValue f v,localLeftValue g v) from localLeftValue_pair f g v (hF1 v (pos_of_gt hv'.1)) (hG1 v (pos_of_gt hv'.1))]
    · rfl
  rw [Finset.sum_congr rfl he]
  symm
  apply Finset.sum_subset
  · intro v hv
    have H:localHasJump f v:=(hJ v).mp hv |>.2
    obtain ⟨l,hl,b,hb,hne⟩:=H
    exact (hK v).mpr ⟨((hJ v).mp hv).1,(localHasJump_pair f g v (hF1 v (pos_of_gt hl)) (hG1 v (pos_of_gt hl))).mpr (Or.inl ⟨l,hl,b,hb,hne⟩)⟩
  · intro v hv hnot
    split_ifs with h
    · have ht':0<v:=pos_of_gt h.1
      have H:¬localHasJump f v:=fun H=>hnot ((hJ v).mpr ⟨h.2,H⟩)
      have he:f v=localLeftValue f v:=by by_contra hh;exact H ((localHasJump_iff_leftValue f v (hF1 v ht')).mpr hh)
      rw [←he,hψ,mul_zero]
    · rfl
#print axioms weightedPairMesh_eventuallyExact
end
end ASEP1D
