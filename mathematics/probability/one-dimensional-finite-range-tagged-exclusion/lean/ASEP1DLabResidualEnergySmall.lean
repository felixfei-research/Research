import ASEP1DLabEndpointEnergyError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem real_sub_square_young (x y e:ℝ) (he:0<e):(x-y)^2≤(1+e)*x^2+(1+1/e)*y^2:=by
  have H:0≤(e*x+y)^2/e:=div_nonneg (sq_nonneg _) he.le
  have E:(e*x+y)^2/e=e*x^2+2*x*y+y^2/e:=by field_simp;ring
  rw [E] at H
  apply sub_nonneg.mp
  rw [show ((1+e)*x^2+(1+1/e)*y^2)-(x-y)^2=e*x^2+2*x*y+y^2/e by ring]
  exact H
theorem boundedResidual_energy {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) (hX:Measurable X) (hY:Measurable Y) (A B:ℝ) (hA:∀a,|X a|≤A) (hB:∀a,|Y a|≤B)
    (e:ℝ) (he:0<e):
    (∫a,(X a-Y a)^2∂μ)≤(1+e)*(∫a,X a^2∂μ)+(1+1/e)*B^2:=by
  have hB0:0≤B:=by
    by_contra! h
    have hn:∀ᵐa∂μ,False:=Eventually.of_forall fun a=>not_lt_of_ge ((abs_nonneg (Y a)).trans (hB a)) h
    have hz:μ=0:=by simpa using hn
    have H:μ Set.univ=1:=measure_univ
    rw [hz] at H
    simp at H
  have hX2:MemLp X 2 μ:=MemLp.of_bound hX.stronglyMeasurable.aestronglyMeasurable A (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hA _)
  have hY2:MemLp Y 2 μ:=MemLp.of_bound hY.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hB _)
  have hi:Integrable (fun a=>X a^2) μ:=by simpa only [pow_two] using hX2.integrable_mul hX2
  have hj:Integrable (fun a=>(X a-Y a)^2) μ:=by simpa only [pow_two] using (hX2.sub hY2).integrable_mul (hX2.sub hY2)
  have hcoef:0≤1+1/e:=by positivity
  calc
    _≤∫a,(1+e)*X a^2+(1+1/e)*B^2∂μ:=integral_mono hj ((hi.const_mul _).add (integrable_const _)) (fun a=>(real_sub_square_young (X a) (Y a) e he).trans (add_le_add_left (mul_le_mul_of_nonneg_left (by rw [←sq_abs (Y a)];exact (sq_le_sq₀ (abs_nonneg _) hB0).mpr (hB a)) hcoef) _))
    _=_:=by rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const];simp
theorem labResidual_shortEnergyBoth (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (e:ℝ) (he:0<e):
    let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
    let J2:ℝ:=(∑z∈S,p z)*(2*((R+3*L:ℤ):ℝ)+1)*(2*J)
    let E:=∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1
    let δ:ℝ:=(t:ℝ)-(s:ℝ)
    let B:ℝ:=(1+e)*δ*E+((1+e)*2*C*J2+(1+1/e)*J^2)*δ^2
    (∫a,(labForwardResidual S p R L F s t a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤B ∧
    (∫a,(labBackwardResidual S p R L F s t a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤B:=by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let J2:ℝ:=(∑z∈S,p z)*(2*((R+3*L:ℤ):ℝ)+1)*(2*J)
  let E:=∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1
  let δ:ℝ:=(t:ℝ)-(s:ℝ)
  let X:LabTrajectory→ℝ:=fun a=>F (a t)-F (a s)
  let Y:=labTrajectoryIntegral s t (labEnvGenerator S p R L F)
  let Z:=labTrajectoryIntegral s t (labEnvGenerator S (reversedLineRate p) R L F)
  have hX:Measurable X:=(hM.comp (measurable_pi_apply t)).sub (hM.comp (measurable_pi_apply s))
  have hY:Measurable Y:=(labTrajectoryIntegral_past s t hst _ (labEnvGenerator_measurable S p R L F hM)).mono (labPast_le t) le_rfl
  have hZ':Measurable Z:=(labTrajectoryIntegral_past s t hst _ (labEnvGenerator_measurable S (reversedLineRate p) R L F hM)).mono (labPast_le t) le_rfl
  have hXb:∀a,|X a|≤2*C:=fun a=>(abs_sub _ _).trans (by linarith [hC (a s),hC (a t)])
  have hYb:∀a,|Y a|≤J*δ:=labTrajectoryIntegral_bound s t hst _ J (labEnvGenerator_bound S p hp R L hR (by omega) F C hC)
  have hZb:∀a,|Z a|≤J*δ:=by
    intro a
    have H:=labTrajectoryIntegral_bound s t hst _ _ (labEnvGenerator_bound S (reversedLineRate p) (fun z=>hp (-z)) R L hR (by omega) F C hC) a
    rw [reversedLineRate_sum S hSym p] at H
    exact H
  have hEnd:=labMixture_endpointEnergyBound S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst
  change (∫a,X a^2∂μ)≤δ*E+2*C*J2*δ^2 at hEnd
  have H1:=boundedResidual_energy μ X Y hX hY (2*C) (J*δ) hXb hYb e he
  have H2:=boundedResidual_energy μ (fun a=>-X a) Z hX.neg hZ' (2*C) (J*δ) (fun a=>by rw [abs_neg];exact hXb a) hZb e he
  simp_rw [neg_sq] at H2
  constructor
  · change (∫a,(X a-Y a)^2∂μ)≤_
    apply H1.trans
    calc
      _≤(1+e)*(δ*E+2*C*J2*δ^2)+(1+1/e)*(J*δ)^2:=add_le_add_right (mul_le_mul_of_nonneg_left hEnd (by positivity)) _
      _=_:=by unfold δ E J2 J;ring
  · have hEq:∀a,labBackwardResidual S p R L F s t a=-X a-Z a:=by intro a;unfold labBackwardResidual X Z;ring
    simp_rw [hEq]
    apply H2.trans
    calc
      _≤(1+e)*(δ*E+2*C*J2*δ^2)+(1+1/e)*(J*δ)^2:=add_le_add_right (mul_le_mul_of_nonneg_left hEnd (by positivity)) _
      _=_:=by unfold δ E J2 J;ring
#print axioms real_sub_square_young
#print axioms boundedResidual_energy
#print axioms labResidual_shortEnergyBoth
end
end ASEP1D
