import ASEP1DLineDualDiffusiveNorm
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def rankStepVariationMesh (S:Finset ℤ) (s d:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
    ∑i∈Finset.range n,actualRankStepAbs S a (rankMeshTime s d i) d
theorem rankStepVariationMesh_nonneg (S:Finset ℤ) (s d:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤rankStepVariationMesh S s d n a:=Finset.sum_nonneg (fun i hi=>abs_nonneg _)
theorem rankStepVariationMesh_bound (S:Finset ℤ) (s d:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    rankStepVariationMesh S s d n a≤(n:ℝ)*rankStepBound S:=by
  unfold rankStepVariationMesh
  simpa using Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>rankStepTest_bound S _ _)
theorem rankStepVariationMesh_measurable (S:Finset ℤ) (s d:NNReal) (n:ℕ):
    Measurable (rankStepVariationMesh S s d n):=Finset.measurable_sum _ (fun i hi=>actualRankStepAbs_measurable S _ _)
theorem rankStepVariationMesh_powerWeighted (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2) (n k:ℕ):
    (∫a,(rankStepVariationMesh S s d n a)^k*actualRankStepAbs S a (rankMeshTime s d n) d∂pathLaw S ρ hρ hρ1 p hp)≤
      rankStepMomentBound S p d*(∫a,(rankStepVariationMesh S s d n a)^k∂pathLaw S ρ hρ hρ1 p hp):=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let t:=rankMeshTime s d n
  let T:Finset NNReal:=(Finset.range (n+1)).image (rankMeshTime s d)
  have ht:t∈T:=Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
  have hT:∀x∈T,x≤t:=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    unfold t rankMeshTime
    gcongr
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hIdx(i:{j:ℕ//j≤n}):∃j:Fin (actualPalmMarkedTimeSize T+1),actualPalmMarkedTimeGrid T ⟨t,ht⟩ j=rankMeshTime s d i.1:=
    actualPalmMarkedTimeGridContains T ⟨t,ht⟩ _ (Finset.mem_image.mpr ⟨i.1,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr i.2),rfl⟩)
  choose idx hidx using hIdx
  let w:=fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>
      (∑i∈(Finset.range n).attach,|rankStepTest S (a (idx ⟨i.1,by have :=Finset.mem_range.mp i.2;omega⟩)) (a (idx ⟨i.1+1,by have :=Finset.mem_range.mp i.2;omega⟩))|)^k
  have hw:Measurable w:=by
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro i hi
    let j:=idx ⟨i.1,by have :=Finset.mem_range.mp i.2;omega⟩
    let l:=idx ⟨i.1+1,by have :=Finset.mem_range.mp i.2;omega⟩
    have H:Measurable (fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>(a j,a l)):=(measurable_pi_apply j).prodMk (measurable_pi_apply l)
    exact continuous_abs.measurable.comp ((rankStepTest_jointMeasurable S).comp H)
  have hW:∀a,0≤w a∧w a≤((n:ℝ)*rankStepBound S)^k:=by
    intro a
    unfold w
    constructor
    · positivity
    · apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>abs_nonneg _) _ _
      simpa using Finset.sum_le_sum (s:=(Finset.range n).attach) (fun i hi=>rankStepTest_bound S _ _)
  let C:=rankStepMomentBound S p d
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have H:=asepFiniteRangeMarkedHistoryPairWeightedBound D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) t d hd T ht hT w hw _ hW
    (fun z=>|rankStepTest S z.1 z.2|) (fun _=>C)
    (continuous_abs.measurable.comp (rankStepTest_jointMeasurable S)) measurable_const (rankStepBound S+C)
    (fun z=>⟨abs_nonneg _,(rankStepTest_bound S _ _).trans (le_add_of_nonneg_right hC)⟩)
    (fun _=>⟨hC,le_add_of_nonneg_left hm⟩)
    (fun u=>(le_abs_self _).trans (rankStep_abs_transition_bound S p hp u (d:ℝ) d.2 hsmall))
  have E(a:ASEPFiniteRangeMarkedRealTimePath D):w (asepFiniteRangeMarkedHistoryEval D T ⟨t,ht⟩ a)=(rankStepVariationMesh S s d n a)^k:=by
    unfold w rankStepVariationMesh
    congr 1
    conv_rhs => rw [←Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i hi
    unfold asepFiniteRangeMarkedHistoryEval actualRankStepAbs
    rw [hidx,hidx,rankMeshTime_succ]
  simp_rw [E] at H
  change (∫a,(rankStepVariationMesh S s d n a)^k*actualRankStepAbs S a t d ∂pathLaw S ρ hρ hρ1 p hp)≤∫a,(rankStepVariationMesh S s d n a)^k*C∂pathLaw S ρ hρ hρ1 p hp at H
  rw [integral_mul_const,mul_comm] at H
  exact H
#print axioms rankStepVariationMesh_nonneg
#print axioms rankStepVariationMesh_bound
#print axioms rankStepVariationMesh_measurable
#print axioms rankStepVariationMesh_powerWeighted
end
end ASEP1D
