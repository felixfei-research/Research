import ASEP1DLabBackwardResidualWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem boundedOrthogonal_sqAdd {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (X Y Z:Ω→ℝ) (hX:Measurable X) (hY:Measurable Y) (A B:ℝ) (hA:∀a,|X a|≤A) (hB:∀a,|Y a|≤B)
    (hZ:∀ᵐa∂μ,Z a=X a+Y a) (hXY:(∫a,X a*Y a∂μ)=0):
    (∫a,Z a^2∂μ)=(∫a,X a^2∂μ)+(∫a,Y a^2∂μ):=by
  have hX2:MemLp X 2 μ:=MemLp.of_bound hX.stronglyMeasurable.aestronglyMeasurable A (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hA _)
  have hY2:MemLp Y 2 μ:=MemLp.of_bound hY.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hB _)
  have hI:Integrable (fun a=>X a^2) μ:=by simpa only [pow_two] using hX2.integrable_mul hX2
  have hJ:Integrable (fun a=>Y a^2) μ:=by simpa only [pow_two] using hY2.integrable_mul hY2
  have hK:Integrable (fun a=>X a*Y a) μ:=hX2.integrable_mul hY2
  calc
    _=∫a,(X a+Y a)^2∂μ:=integral_congr_ae (hZ.mono fun a ha=>by rw [ha])
    _=∫a,(X a^2+Y a^2)+2*(X a*Y a)∂μ:=by apply integral_congr_ae;exact Eventually.of_forall fun a=>by ring
    _=_:=by
      change (∫a,((fun a=>X a^2)+(fun a=>Y a^2)) a+2*(X a*Y a)∂μ)=_
      rw [integral_add (hI.add hJ) (hK.const_mul 2)]
      simp only [Pi.add_apply]
      rw [integral_add hI hJ,integral_const_mul,hXY]
      ring
theorem labForwardResidual_energyAdd (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t u:NNReal) (hst:s≤t) (htu:t≤u) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    let μ:=labMixtureLaw S ρ hρ hρ1 p hp
    (∫a,(labForwardResidual S p R L F s u a)^2∂μ)=
      (∫a,(labForwardResidual S p R L F s t a)^2∂μ)+(∫a,(labForwardResidual S p R L F t u a)^2∂μ):=by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let X:=labForwardResidual S p R L F s t
  let Y:=labForwardResidual S p R L F t u
  let Z:=labForwardResidual S p R L F s u
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let A:=2*C+J*((t:ℝ)-(s:ℝ))
  let B:=2*C+J*((u:ℝ)-(t:ℝ))
  have hX:@Measurable _ _ (labPast t) _ X:=labForwardResidual_past S p R L F hM s t hst
  have hY:Measurable Y:=(labForwardResidual_past S p R L F hM t u htu).mono (labPast_le u) le_rfl
  have hA:∀a,|X a|≤A:=labForwardResidual_bound S p hp s t hst R L hR (by omega) F C hC
  have hB:∀a,|Y a|≤B:=labForwardResidual_bound S p hp t u htu R L hR (by omega) F C hC
  have hA0:0≤A:=(abs_nonneg (X default)).trans (hA default)
  have hXY:(∫a,X a*Y a∂μ)=0:=labForwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC t u htu X hX A hA0 hA
  exact boundedOrthogonal_sqAdd μ X Y Z (hX.mono (labPast_le t) le_rfl) hY A B hA hB ((labForwardResidual_addAE S hS ρ hρ hρ1 p hp s t u hst htu R L hR (by omega) hZ F hF hM C hC).mono fun a ha=>ha.symm) hXY
theorem labBackwardResidual_energyAdd (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t u:NNReal) (hst:s≤t) (htu:t≤u) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    let μ:=labMixtureLaw S ρ hρ hρ1 p hp
    (∫a,(labBackwardResidual S p R L F s u a)^2∂μ)=
      (∫a,(labBackwardResidual S p R L F s t a)^2∂μ)+(∫a,(labBackwardResidual S p R L F t u a)^2∂μ):=by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let X:=labBackwardResidual S p R L F s t
  let Y:=labBackwardResidual S p R L F t u
  let Z:=labBackwardResidual S p R L F s u
  let J:ℝ:=(∑z∈S,reversedLineRate p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let A:=2*C+J*((t:ℝ)-(s:ℝ))
  let B:=2*C+J*((u:ℝ)-(t:ℝ))
  have hX:Measurable X:=(labBackwardResidual_future S p R L F hM s t hst).mono (labFuture_le s) le_rfl
  have hY:@Measurable _ _ (labFuture t) _ Y:=labBackwardResidual_future S p R L F hM t u htu
  have hA:∀a,|X a|≤A:=labBackwardResidual_bound S p hp s t hst R L hR (by omega) F C hC
  have hB:∀a,|Y a|≤B:=labBackwardResidual_bound S p hp t u htu R L hR (by omega) F C hC
  have hB0:0≤B:=(abs_nonneg (Y default)).trans (hB default)
  have hYX:(∫a,Y a*X a∂μ)=0:=labBackwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst Y hY B hB0 hB
  have hXY:(∫a,X a*Y a∂μ)=0:=by simpa only [mul_comm] using hYX
  exact boundedOrthogonal_sqAdd μ X Y Z hX (hY.mono (labFuture_le t) le_rfl) A B hA hB ((labBackwardResidual_addAE S hS ρ hρ hρ1 p hp s t u hst htu R L hR (by omega) hZ F hF hM C hC).mono fun a ha=>ha.symm) hXY
#print axioms boundedOrthogonal_sqAdd
#print axioms labForwardResidual_energyAdd
#print axioms labBackwardResidual_energyAdd
end
end ASEP1D
