import SteklovEnergyHilbert
import SteklovGenericHarmonic
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000
def steklovEnergyTrace (K : DiameterAlignedBody) : steklovEnergySpace K→L[ℝ] SteklovTraceL2 K :=
  (steklovH1Trace K).comp (steklovEnergyEquiv K).symm.toContinuousLinearMap
theorem steklov_energy_equiv_actual (K : DiameterAlignedBody) (u : steklovH1 K) :
    (steklovEnergyEquiv K u).val=steklovEnergyMap K u.val := rfl

theorem steklov_energy_trace_actual (K : DiameterAlignedBody) (u : steklovH1 K) :
    steklovEnergyTrace K (steklovEnergyEquiv K u)=steklovTraceMap K u.val := by
  change steklovH1Trace K ((steklovEnergyEquiv K).symm (steklovEnergyEquiv K u))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem steklov_energy_trace_norm (K : DiameterAlignedBody) (x : steklovEnergySpace K) :
    ‖steklovEnergyTrace K x‖≤‖x‖ := by
  let u:=(steklovEnergyEquiv K).symm x
  have hEq : steklovEnergyEquiv K u=x := (steklovEnergyEquiv K).apply_symm_apply x
  rw [←hEq,steklov_energy_trace_actual]
  have H := steklov_energy_norm_sq K u.val
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖steklovTraceMap K u.val‖^2≤‖steklovEnergyMap K u.val‖^2
  nlinarith [sq_nonneg ‖steklovDxMap K u.val‖,sq_nonneg ‖steklovDyMap K u.val‖]

theorem steklov_energy_trace_compact (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier) :
    EndoSequentialCompactLinear (E:=steklovEnergySpace K) (F:=SteklovTraceL2 K) (steklovEnergyTrace K) := by
  intro x hx
  obtain ⟨M,hM⟩:=hx
  let E:=(steklovEnergyEquiv K).symm.toContinuousLinearMap
  let u (n : ℕ):=E (x n)
  have hU (n : ℕ) : ‖u n‖≤‖E‖*M :=
    (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  obtain ⟨v,φ,hφ,_,_,hT,_⟩:=steklov_physical_rellich_trace K hc u (‖E‖*M) hU
  exact ⟨steklovH1Trace K v,φ,hφ,hT⟩

#print axioms steklov_energy_trace_actual
#print axioms steklov_energy_trace_norm
#print axioms steklov_energy_trace_compact
end SharpSteklov
