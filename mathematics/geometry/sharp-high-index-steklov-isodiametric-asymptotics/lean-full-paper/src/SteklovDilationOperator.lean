import SteklovDilationL2

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

def steklovDilationOpFun (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (u : SteklovBulkL2 K) : SteklovBulkL2 K :=
  (steklov_dilation_memLp K hc hs hs1 (Lp.memLp u)).toLp (u ∘ steklovDilation c s)

theorem steklov_dilation_op_actual (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    steklovDilationOpFun K hc hs hs1 (hf.toLp f)=
      (steklov_dilation_memLp K hc hs hs1 hf).toLp (f ∘ steklovDilation c s) := by
  apply MemLp.toLp_congr
  exact steklov_dilation_ae_congr K hc hs hs1 hf.coeFn_toLp

def steklovDilationLinear (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) : SteklovBulkL2 K →ₗ[ℝ] SteklovBulkL2 K where
  toFun:=steklovDilationOpFun K hc hs hs1
  map_add' := by
    intro u v
    have h := steklov_dilation_ae_congr K hc hs hs1 (Lp.coeFn_add u v)
    unfold steklovDilationOpFun
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact h
  map_smul' := by
    intro r u
    have h := steklov_dilation_ae_congr K hc hs hs1 (Lp.coeFn_smul r u)
    unfold steklovDilationOpFun
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact h

def steklovDilationOp (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) : SteklovBulkL2 K →L[ℝ] SteklovBulkL2 K :=
  (steklovDilationLinear K hc hs hs1).mkContinuous s⁻¹ (fun u=>by
    change ‖steklovDilationOpFun K hc hs hs1 u‖≤_
    have H:=steklov_dilation_L2norm K hc hs hs1 (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at H)

theorem steklov_dilation_op_norm_le (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (u : SteklovBulkL2 K) :
    ‖steklovDilationOp K hc hs hs1 u‖≤s⁻¹*‖u‖ := by
  have H:=steklov_dilation_L2norm K hc hs hs1 (Lp.memLp u)
  rwa [Lp.toLp_coeFn] at H

#print axioms steklov_dilation_op_actual
#print axioms steklov_dilation_op_norm_le
end SharpSteklov
