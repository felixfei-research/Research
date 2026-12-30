import ASEPGenericRealScaleEndpointMartingale
import ASEPGenericRealScaledEndpointL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericRealScalePhysicalEndpoint {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F M:NNReal→Ω→ℝ) (hF:∀t,MemLp (F t) 2 μ) (hM:∀t,MemLp (M t) 2 μ)
    (h0:∀ᵐz∂μ,F 0 z=M 0 z)
    (hL:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F T z-M T z)^2 ∂μ)) atTop (𝓝 0))
    (c:ℝ) (hc:0≤c) (hE:∀t,(∫z,(M t z)^2 ∂μ)=(t:ℝ)*c)
    (hD:∀s t:NNReal,s≤t→(∫z,(M t z-M s z)^2 ∂μ)=((t:ℝ)-(s:ℝ))*c)
    (t:NNReal):
    Tendsto (fun r:ℝ=>∫z,|r⁻¹*F ((r^2).toNNReal*t) z-(⌊r⌋₊:ℝ)⁻¹*F (((⌊r⌋₊^2:ℕ):NNReal)*t) z| ∂μ) atTop (𝓝 0):=by
  let R:=fun r:ℝ=>(r^2).toNNReal*t
  let N:=fun r:ℝ=>((⌊r⌋₊^2:ℕ):NNReal)*t
  let A:=fun r z=>r⁻¹*(F (R r) z-M (R r) z)
  let B:=fun r z=>r⁻¹*M (R r) z-(⌊r⌋₊:ℝ)⁻¹*M (N r) z
  let C:=fun r z=>(⌊r⌋₊:ℝ)⁻¹*(F (N r) z-M (N r) z)
  let D:=fun r z=>r⁻¹*F (R r) z-(⌊r⌋₊:ℝ)⁻¹*F (N r) z
  have hA:Tendsto (fun r=>∫z,|A r z| ∂μ) atTop (𝓝 0):=asepGenericRealScaledEndpointL1 μ F M hF hM h0 hL t
  have hB:Tendsto (fun r=>∫z,|B r z| ∂μ) atTop (𝓝 0):=asepGenericRealScaleEndpointMartingale μ M hM c hc hE hD t
  have hC: Tendsto (fun r=>∫z,|C r z| ∂μ) atTop (𝓝 0):=
    (asepGenericScaledEndpointL1 μ F M hF hM h0 hL t).comp (tendsto_nat_floor_atTop)
  have hI(r:ℝ):Integrable (fun z=>|D r z|) μ:=(((hF _).const_mul _).sub ((hF _).const_mul _)).integrable (by norm_num) |>.abs
  have hAI(r:ℝ):Integrable (fun z=>|A r z|) μ:=(((hF _).sub (hM _)).const_mul _).integrable (by norm_num) |>.abs
  have hBI(r:ℝ):Integrable (fun z=>|B r z|) μ:=(((hM _).const_mul _).sub ((hM _).const_mul _)).integrable (by norm_num) |>.abs
  have hCI(r:ℝ):Integrable (fun z=>|C r z|) μ:=(((hF _).sub (hM _)).const_mul _).integrable (by norm_num) |>.abs
  apply squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) _ (show Tendsto (fun r=> (∫z,|A r z| ∂μ)+(∫z,|B r z| ∂μ)+(∫z,|C r z| ∂μ)) atTop (𝓝 0) by simpa only [add_zero] using (hA.add hB).add hC)
  intro r
  change (∫z,|D r z| ∂μ)≤_
  calc
    _≤∫z,|A r z|+|B r z|+|C r z| ∂μ:=by
      apply integral_mono (hI r) (((hAI r).add (hBI r)).add (hCI r))
      intro z
      change |D r z|≤|A r z|+|B r z|+|C r z|
      have H:D r z=A r z+B r z-C r z:=by unfold D A B C;ring
      rw [H]
      exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _=_:=by
      have H:=integral_add ((hAI r).add (hBI r)) (hCI r)
      simp only [Pi.add_apply] at H
      rw [H,integral_add (hAI r) (hBI r)]
#print axioms asepGenericRealScalePhysicalEndpoint
end
end ASEPTwoPin
