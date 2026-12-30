import ASEP1DGenericWeightedEndpointCharacteristicTransfer
import ASEPGenericRealScalePhysicalEndpoint
import ASEPGenericEndpointCharacteristicTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4500000
theorem genericWeightedScalarEndpointCharacteristic {Ω α:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (l:Filter α) (F X:α→ℕ→Ω→ℝ) (hF:∀n i,MemLp (F n i) 2 μ) (hX:∀n i,MemLp (X n i) 2 μ)
    (hL:∀i,Tendsto (fun n=>∫a,|F n i a-X n i a|∂μ) l (𝓝 0))
    (W:α→Ω→ℂ) (hW:∀n,AEStronglyMeasurable (W n) μ) (hWn:∀n,∀ᵐa∂μ,‖W n a‖≤1)
    (m:ℕ) (k:ℕ→ℝ):
    let f:=fun (H:α→ℕ→Ω→ℝ) (n:α) a=>∑i∈Finset.range m,k i*(H n (i+1) a-H n i a)
    Tendsto (fun n=>‖(∫a,W n a*asepCharacteristicPhase (f F n a)∂μ)-(∫a,W n a*asepCharacteristicPhase (f X n a)∂μ)‖) l (𝓝 0):=by
  have H:=genericWeightedEndpointCharacteristicTransfer μ l F (fun _ _ _=>0) X (fun _ _ _=>0) hF
    (fun _ _=>MemLp.zero) hX (fun _ _=>MemLp.zero) hL (fun _=>by simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=l))) W hW hWn m k (fun _=>0)
  simpa only [zero_mul,add_zero] using H
#print axioms genericWeightedScalarEndpointCharacteristic
end
end ASEP1D
