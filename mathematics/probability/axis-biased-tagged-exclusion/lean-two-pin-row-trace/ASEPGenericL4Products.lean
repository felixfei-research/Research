import ASEPActualPalmBoundedL4CountableMaximal
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericL4Square {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (f:Ω→ℝ)(hf:MemLp f 4 μ):MemLp (fun z=>(f z)^2) 2 μ:=by
  letI:(4:ENNReal).HolderTriple 4 2:=⟨by
    apply (ENNReal.toReal_eq_toReal (by simp [ENNReal.inv_ne_top]) (by simp [ENNReal.inv_ne_top])).mp
    norm_num [ENNReal.toReal_add,ENNReal.inv_ne_top,ENNReal.toReal_inv,ENNReal.toReal_div]⟩
  simpa only [pow_two] using hf.mul' (r:=2) hf
theorem asepGenericL4Cube {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (f:Ω→ℝ)(hf:MemLp f 4 μ):MemLp (fun z=>(f z)^3) (4/3) μ:=by
  letI:(2:ENNReal).HolderTriple 4 (4/3):=⟨by
    apply (ENNReal.toReal_eq_toReal (by simp [ENNReal.inv_ne_top]) (by simp [ENNReal.inv_ne_top])).mp
    norm_num [ENNReal.toReal_add,ENNReal.inv_ne_top,ENNReal.toReal_inv,ENNReal.toReal_div]⟩
  have H:=hf.mul' (r:=4/3) (asepGenericL4Square f hf)
  simpa only [pow_succ] using H
theorem asepGenericL4FourthProduct {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (f g:Ω→ℝ)(hf:MemLp f 4 μ)(hg:MemLp g 4 μ):Integrable (fun z=>(f z)^3*g z) μ:=by
  letI:(4/3:ENNReal).HolderTriple 4 1:=⟨by
    apply (ENNReal.toReal_eq_toReal (by simp [ENNReal.inv_ne_top]) (by simp [ENNReal.inv_ne_top])).mp
    norm_num [ENNReal.toReal_add,ENNReal.inv_ne_top,ENNReal.toReal_inv,ENNReal.toReal_div]⟩
  exact (asepGenericL4Cube f hf).integrable_mul hg
theorem asepGenericL4Fourth {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (f:Ω→ℝ)(hf:MemLp f 4 μ):Integrable (fun z=>(f z)^4) μ:=by
  simpa only [pow_succ] using asepGenericL4FourthProduct f f hf hf
#print axioms asepGenericL4Square
#print axioms asepGenericL4Cube
#print axioms asepGenericL4FourthProduct
#print axioms asepGenericL4Fourth
end
end ASEPTwoPin
