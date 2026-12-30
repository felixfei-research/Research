import ASEPGenericL4Products
import ASEPGenericMartingaleSquareIncrement
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericL4MartingaleStep {Ω:Type*} {m m₀:MeasurableSpace Ω} (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ]
    (f d v:Ω→ℝ) (hf:MemLp f 4 μ) (hd:MemLp d 4 μ) (hfa:@StronglyMeasurable Ω ℝ _ m₀ f)
    (K C:ℝ) (hK:0≤K) (hC:0≤C) (hv: @AEStronglyMeasurable Ω ℝ _ m m v μ) (hvB:∀ᵐz∂μ,0≤v z∧v z≤K)
    (hzero:∀S:Set Ω,@MeasurableSet Ω m₀ S→∫z in S,d z ∂μ=0)
    (hvar:∀S:Set Ω,@MeasurableSet Ω m₀ S→∫z in S,(d z)^2-v z ∂μ=0)
    (h4:(∫z,(d z)^4 ∂μ)≤C):
    (∫z,(f z+d z)^4 ∂μ)≤(∫z,(f z)^4 ∂μ)+8*K*(∫z,(f z)^2 ∂μ)+3*C:=by
  letI:MeasurableSpace Ω:=m
  have hf2:=asepGenericL4Square f hf
  have hd2:=asepGenericL4Square d hd
  have hf4:=asepGenericL4Fourth f hf
  have hd4:=asepGenericL4Fourth d hd
  have hf2I:Integrable (fun z=>(f z)^2) μ:=hf2.integrable (by norm_num)
  have hd2I:Integrable (fun z=>(d z)^2) μ:=hd2.integrable (by norm_num)
  have hvI:Integrable v μ:=Integrable.of_bound hv K (hvB.mono fun z h=>by rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2)
  have hvA:∀ᵐz∂μ,‖v z‖≤K:=hvB.mono fun z h=>by rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2
  have hfv:Integrable (fun z=>(f z)^2*v z) μ:=by simpa only [mul_comm] using hf2I.bdd_mul' hv hvA
  have hfd:Integrable (fun z=>(f z)^2*(d z)^2) μ:=hf2.integrable_mul hd2
  have hfdv:Integrable (fun z=>(f z)^2*((d z)^2-v z)) μ:=by
    convert hfd.sub hfv using 1;funext z;simp only [Pi.sub_apply];ring
  have hZ:=actualPalmIntegrablePastMultiplierZero hm μ (fun z=>(d z)^2-v z) (hd2I.sub hvI) hvar (fun z=>(f z)^2) (hfa.pow 2) hfdv
  have hcross:(∫z,(f z)^2*(d z)^2 ∂μ)≤K*(∫z,(f z)^2 ∂μ):=by
    have hEq:(fun z=>(f z)^2*((d z)^2-v z))=(fun z=>(f z)^2*(d z)^2-(f z)^2*v z):=by funext z;ring
    rw [hEq,integral_sub hfd hfv] at hZ
    have hh:(∫z,(f z)^2*v z ∂μ)≤∫z,K*(f z)^2 ∂μ:=integral_mono_ae hfv (hf2I.const_mul _) (hvB.mono fun z hz=>by nlinarith [mul_le_mul_of_nonneg_left hz.2 (sq_nonneg (f z))])
    rw [integral_const_mul] at hh
    linarith
  have hf3d:=asepGenericL4FourthProduct f d hf hd
  have hfirst:=actualPalmIntegrablePastMultiplierZero hm μ d (hd.integrable (by norm_num)) hzero (fun z=>(f z)^3) (hfa.pow 3) hf3d
  calc
    _≤∫z,(f z)^4+4*(f z)^3*d z+8*((f z)^2*(d z)^2)+3*(d z)^4 ∂μ:=by
      apply integral_mono (asepGenericL4Fourth _ (hf.add hd)) (((hf4.add (by simpa only [mul_assoc] using hf3d.const_mul 4)).add (hfd.const_mul 8)).add (hd4.const_mul 3))
      intro z
      change (f z+d z)^4≤(f z)^4+4*(f z)^3*d z+8*((f z)^2*(d z)^2)+3*(d z)^4
      nlinarith [sq_nonneg (f z*d z-(d z)^2)]
    _=(∫z,(f z)^4 ∂μ)+8*(∫z,(f z)^2*(d z)^2 ∂μ)+3*(∫z,(d z)^4 ∂μ):=by
      have hP:Integrable (fun z=>4*(f z)^3*d z) μ:=by simpa only [mul_assoc] using hf3d.const_mul 4
      have H1:=integral_add ((hf4.add hP).add (hfd.const_mul 8)) (hd4.const_mul 3)
      have H2:=integral_add (hf4.add hP) (hfd.const_mul 8)
      simp only [Pi.add_apply] at H1 H2
      rw [H1,H2,integral_add hf4 hP]
      simp_rw [mul_assoc (4:ℝ)]
      rw [integral_const_mul,integral_const_mul,integral_const_mul,hfirst]
      ring
    _≤_:=by nlinarith
#print axioms asepGenericL4MartingaleStep
end
end ASEPTwoPin
