import RobinDilationL2

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

def dilationOpFun (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (u : BulkL2 K.carrier) : BulkL2 K.carrier :=
  (dilation_memLp K hc hs hs1 (Lp.memLp u)).toLp (u ∘ dilation c s)

theorem dilation_op_actual (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Point dim→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    dilationOpFun K hc hs hs1 (hf.toLp f)=
      (dilation_memLp K hc hs hs1 hf).toLp (f ∘ dilation c s) := by
  apply MemLp.toLp_congr
  exact dilation_ae_congr K hc hs hs1 hf.coeFn_toLp

def dilationLinear (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) : BulkL2 K.carrier →ₗ[ℝ] BulkL2 K.carrier where
  toFun:=dilationOpFun K hc hs hs1
  map_add' := by
    intro u v
    have h := dilation_ae_congr K hc hs hs1 (Lp.coeFn_add u v)
    unfold dilationOpFun
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact h
  map_smul' := by
    intro r u
    have h := dilation_ae_congr K hc hs hs1 (Lp.coeFn_smul r u)
    unfold dilationOpFun
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact h

def dilationOp (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) : BulkL2 K.carrier →L[ℝ] BulkL2 K.carrier :=
  (dilationLinear K hc hs hs1).mkContinuous (Real.sqrt ((s^dim)⁻¹)) (fun u=>by
    change ‖dilationOpFun K hc hs hs1 u‖≤_
    have H:=dilation_L2norm K hc hs hs1 (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at H)

theorem dilation_op_norm_le (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (u : BulkL2 K.carrier) :
    ‖dilationOp K hc hs hs1 u‖≤Real.sqrt ((s^dim)⁻¹)*‖u‖ := by
  have H:=dilation_L2norm K hc hs hs1 (Lp.memLp u)
  rwa [Lp.toLp_coeFn] at H

#print axioms dilation_op_actual
#print axioms dilation_op_norm_le
end RobinFull
