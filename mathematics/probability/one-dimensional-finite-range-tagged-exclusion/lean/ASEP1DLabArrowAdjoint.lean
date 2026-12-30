import ASEP1DLabMixtureStationaryPair
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labArrowWeightedAdjoint_point (η:ℤ→Bool) (u z:ℤ) (hz:z≠0) (F G:(ℤ→Bool)→ℝ):
    F η*(G (labArrowUpdate η u z)-G η)=
    (if η u=true∧η (u+z)=false then F η*G (η∘Equiv.swap u (u+z)) else 0)-
    (if η u=true∧η (u+z)=false then F η*G η else 0):=by
  rw [labSwapGateIdentity η u z hz G]
  split_ifs <;> ring
theorem labArrowWeightedAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (hz:z≠0)
    (F G:(ℤ→Bool)→ℝ) (hFM:Measurable F) (hGM:Measurable G) (C D:ℝ) (hFC:∀η,|F η|≤C) (hGD:∀η,|G η|≤D):
    (∫η,F η*(G (labArrowUpdate η u z)-G η) ∂palmMeasure ρ hρ hρ1)=
      (∫η,G η*(F (labArrowUpdate η (u+z) (-z))-F η)∂palmMeasure ρ hρ hρ1)+
      ∫η,(F η*G η)*(labOccReal η (u+z)-labOccReal η u)∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let e:=Equiv.swap u (u+z)
  let A:=fun η:ℤ→Bool=>if η u=true∧η (u+z)=false then F η*G η else 0
  let B:=fun η:ℤ→Bool=>if η u=false∧η (u+z)=true then G η*F (η∘e) else 0
  let E:=fun η:ℤ→Bool=>if η u=false∧η (u+z)=true then F η*G η else 0
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hFC default)
  have hD0:0≤D:=(abs_nonneg (G default)).trans (hGD default)
  have hf:Measurable (fun η:ℤ→Bool=>η u):=measurable_pi_apply u
  have hg:Measurable (fun η:ℤ→Bool=>η (u+z)):=measurable_pi_apply (u+z)
  have hmA:Measurable A:=Measurable.ite ((hf (measurableSet_singleton true)).inter (hg (measurableSet_singleton false))) (hFM.mul hGM) measurable_const
  have hmB:Measurable B:=Measurable.ite ((hf (measurableSet_singleton false)).inter (hg (measurableSet_singleton true))) (hGM.mul (hFM.comp (linePermutation_measurable e))) measurable_const
  have hmE:Measurable E:=Measurable.ite ((hf (measurableSet_singleton false)).inter (hg (measurableSet_singleton true))) (hFM.mul hGM) measurable_const
  have hAb:∀η,‖A η‖≤C*D:=by
    intro η;unfold A;split_ifs <;> rw [Real.norm_eq_abs]
    · rw [abs_mul];exact mul_le_mul (hFC _) (hGD _) (abs_nonneg _) hC0
    · simp;positivity
  have hBb:∀η,‖B η‖≤C*D:=by
    intro η;unfold B;split_ifs <;> rw [Real.norm_eq_abs]
    · rw [abs_mul,mul_comm];exact mul_le_mul (hFC _) (hGD _) (abs_nonneg _) hC0
    · simp;positivity
  have hEb:∀η,‖E η‖≤C*D:=by
    intro η;unfold E;split_ifs <;> rw [Real.norm_eq_abs]
    · rw [abs_mul];exact mul_le_mul (hFC _) (hGD _) (abs_nonneg _) hC0
    · simp;positivity
  have hIA:Integrable A μ:=Integrable.of_bound hmA.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall hAb)
  have hIB:Integrable B μ:=Integrable.of_bound hmB.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall hBb)
  have hIE:Integrable E μ:=Integrable.of_bound hmE.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall hEb)
  have hIBs:Integrable (fun η:ℤ→Bool=>B (η∘e)) μ:=Integrable.of_bound (hmB.comp (linePermutation_measurable e)).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun η=>hBb _)
  have hBswap(η:ℤ→Bool):B (η∘e)=(if η u=true∧η (u+z)=false then F η*G (η∘e) else 0):=by
    have he:((η∘e)∘e)=η:=by
      funext x
      change η (e (e x))=η x
      simp [e,Equiv.swap_apply_self]
    unfold B
    rw [he]
    simp [e,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,and_comm,mul_comm]
  have hLeft:(fun η=>F η*(G (labArrowUpdate η u z)-G η))=(fun η=>B (η∘e)-A η):=by
    funext η
    rw [labArrowWeightedAdjoint_point η u z hz F G,hBswap]
  have hRight:(fun η=>G η*(F (labArrowUpdate η (u+z) (-z))-F η))=(fun η=>B η-E η):=by
    funext η
    rw [labArrowWeightedAdjoint_point η (u+z) (-z) (by omega) G F]
    unfold B E
    rw [show u+z+-z=u by ring]
    simp [e,Equiv.swap_comm,and_comm,mul_comm]
  have hDiff:(fun η=>(F η*G η)*(labOccReal η (u+z)-labOccReal η u))=(fun η=>E η-A η):=by
    funext η
    unfold A E labOccReal
    cases hu:η u <;> cases hv:η (u+z) <;> simp [hu,hv]
  rw [hLeft,hRight,hDiff,integral_sub hIBs hIA,integral_sub hIB hIE,integral_sub hIE hIA,
    ←integral_map (linePermutation_measurable e).aemeasurable hmB.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  ring
#print axioms labArrowWeightedAdjoint_point
#print axioms labArrowWeightedAdjoint
end
end ASEP1D
