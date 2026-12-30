import ASEP1DJumpDynkinLinear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem hilbertRangeFactorization {V H G:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A:V→ₗ[ℝ] H) (B:V→ₗ[ℝ] G) (C:ℝ) (hC:0≤C)
    (h:∀v,‖B v‖≤C*‖A v‖):
    ∃K:H→L[ℝ] G,∀v,K (A v)=B v:=by
  let R:=LinearMap.range A
  let Q:=R.topologicalClosure
  have hEq(v w:V)(e:A v=A w):B v=B w:=by
    have E:=h (v-w)
    rw [map_sub,map_sub,e,sub_self,norm_zero,mul_zero,norm_le_zero_iff] at E
    exact sub_eq_zero.mp E
  let pre: R→V:=fun x=>Classical.choose (LinearMap.mem_range.mp x.property)
  have hpre(x:R):A (pre x)=x:=Classical.choose_spec (LinearMap.mem_range.mp x.property)
  let b:R→ₗ[ℝ] G:={
    toFun:=B ∘ pre
    map_add' :=by
      intro x y
      change B (pre (x+y))=B (pre x)+B (pre y)
      rw [←map_add]
      apply hEq
      rw [hpre,map_add,hpre,hpre]
      rfl
    map_smul' :=by
      intro c x
      change B (pre (c•x))=c•B (pre x)
      rw [←map_smul]
      apply hEq
      rw [hpre,map_smul,hpre]
      rfl }
  have hb(x:R):‖b x‖≤C*‖x‖:=by
    change ‖B (pre x)‖≤_
    have E:=h (pre x)
    rw [hpre] at E
    exact E
  let bL:=b.mkContinuous C hb
  let e: R→L[ℝ] Q:=(Submodule.inclusion R.le_topologicalClosure).mkContinuous 1 (fun x=>by simp [Submodule.coe_norm,Submodule.coe_inclusion])
  have hE(x:R):((e x:Q):H)=x:=rfl
  have he:Isometry e:=Isometry.of_dist_eq (fun x y=>by rw [Subtype.dist_eq,Subtype.dist_eq,hE,hE])
  have hed:DenseRange e:=by
    intro q
    obtain ⟨x,hx,hxt⟩:=mem_closure_iff_seq_limit.mp q.property
    let v:=fun n=>(⟨x n,hx n⟩:R)
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n=>e (v n),fun n=>⟨v n,rfl⟩,?_⟩
    apply tendsto_subtype_rng.mpr
    exact hxt
  letI:CompleteSpace Q:=by haveI:IsClosed (Q:Set H):=R.isClosed_topologicalClosure;infer_instance
  let K: H→L[ℝ] G:=(bL.extend e hed he.isUniformInducing).comp Q.orthogonalProjection
  refine ⟨K,fun v=>?_⟩
  let r:R:=⟨A v,LinearMap.mem_range.mpr ⟨v,rfl⟩⟩
  have eq:((e r:Q):H)=A v:=hE r
  change (bL.extend e hed he.isUniformInducing) (Q.orthogonalProjection (A v))=B v
  rw [←eq,Submodule.orthogonalProjection_mem_subspace_eq_self,bL.extend_eq]
  change B (pre r)=B v
  apply hEq
  exact hpre r
theorem hilbertFactor_weakTransfer {H G:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (K:H→L[ℝ] G) (X:ℕ→H) (x:H)
    (hX:∀v,Tendsto (fun n=>inner ℝ v (X n)) atTop (𝓝 (inner ℝ v x))):
    ∀w,Tendsto (fun n=>inner ℝ w (K (X n))) atTop (𝓝 (inner ℝ w (K x))) :=by
  intro w
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hX (K.adjoint w)
#print axioms hilbertRangeFactorization
#print axioms hilbertFactor_weakTransfer
end
end ASEP1D
