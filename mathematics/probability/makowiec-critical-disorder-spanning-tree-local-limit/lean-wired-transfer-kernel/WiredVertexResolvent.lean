import WiredEdgeKernels
open Set Filter Topology Submodule
open scoped ENNReal InnerProductSpace
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

noncomputable def incidence (N : Network V E) (e : E) : L2 V :=
  Real.sqrt (N.conductance e) • (vertexDelta (N.head e)-vertexDelta (N.tail e))

theorem incidence_pairing (N : Network V E) (e : E) (u : L2 V) :
    ⟪incidence N e,u⟫_ℝ = edgeGrad N u e := by
  simp [incidence,edgeGrad,real_inner_smul_left,inner_sub_left,vertexDelta,lp.inner_single_left]

theorem edge_basis_pairing (g : L2 E) (e : E) : ⟪vertexDelta e,g⟫_ℝ=g e := by
  simp [vertexDelta,lp.inner_single_left]

noncomputable def vertexLifted (N : Network V E) (ε : ℝ) (x : L2 V) : SumHilbert V E :=
  (scaledGraph N ε).starProjection (WithLp.toLp 2 ((Real.sqrt ε)⁻¹ • x,0))

noncomputable def vertexResolvent (N : Network V E) (ε : ℝ) (x : L2 V) : L2 V :=
  (Real.sqrt ε)⁻¹ • (vertexLifted N ε x).fst

theorem vertex_resolvent_in_graph (N : Network V E) (ε : ℝ) (x : L2 V) :
    (vertexResolvent N ε x,(vertexLifted N ε x).snd)∈graph N :=
  (scaledGraph N ε).starProjection_apply_mem _

theorem vertex_resolvent_weak (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) (z : L2 V×L2 E) (hz : z∈graph N) :
    ε*⟪vertexResolvent N ε x,z.1⟫_ℝ+⟪(vertexLifted N ε x).snd,z.2⟫_ℝ=⟪x,z.1⟫_ℝ := by
  have H := (scaledGraph N ε).starProjection_inner_eq_zero
    (WithLp.toLp 2 ((Real.sqrt ε)⁻¹ • x,0)) _ (trial_mem_scaled N hε z hz)
  change ⟪WithLp.toLp 2 ((Real.sqrt ε)⁻¹ • x,0) - vertexLifted N ε x,
      WithLp.toLp 2 ((Real.sqrt ε)•z.1,z.2)⟫_ℝ=0 at H
  simp only [inner_sub_left,WithLp.prod_inner_apply,WithLp.ofLp_toLp,
    real_inner_smul_right,real_inner_smul_left,inner_zero_left,add_zero] at H
  unfold vertexResolvent
  rw [real_inner_smul_left,←mul_assoc]
  have hc : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hh : ε*(Real.sqrt ε)⁻¹=Real.sqrt ε := by
    rw [←div_eq_mul_inv]
    exact (div_eq_iff hc).2 (by rw [←pow_two,Real.sq_sqrt hε.le])
  rw [hh]
  rw [←mul_assoc, mul_inv_cancel₀ hc,one_mul] at H
  change ⟪x,z.1⟫_ℝ-(Real.sqrt ε*⟪(vertexLifted N ε x).fst,z.1⟫_ℝ+
    ⟪(vertexLifted N ε x).snd,z.2⟫_ℝ)=0 at H
  linarith

theorem regularized_kernel_is_transfer_current (N : Network V E) {ε : ℝ} (hε : 0<ε) (e f : E) :
    regularizedKernel N ε e f = ⟪incidence N e,vertexResolvent N ε (incidence N f)⟫_ℝ := by
  let p := (vertexResolvent N ε (incidence N f),(vertexLifted N ε (incidence N f)).snd)
  have hp : p∈graph N := vertex_resolvent_in_graph N ε _
  have hweak (z : L2 V × L2 E) (hz : z∈graph N) :
      ε*⟪p.1,z.1⟫_ℝ+⟪p.2,z.2⟫_ℝ=⟪vertexDelta f,z.2⟫_ℝ := by
    rw [edge_basis_pairing,show z.2 f=edgeGrad N z.1 f from hz f,←incidence_pairing]
    exact vertex_resolvent_weak N hε _ z hz
  have hu := weak_inverse_unique N hε (vertexDelta f) hp hweak
  rw [incidence_pairing]
  change regularized N ε (vertexDelta f) e = edgeGrad N p.1 e
  rw [←show p.2 e = edgeGrad N p.1 e from hp e,hu]

end WiredTransfer
