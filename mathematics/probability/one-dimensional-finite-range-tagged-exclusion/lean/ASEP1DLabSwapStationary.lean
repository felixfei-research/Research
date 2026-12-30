import ASEP1DLabComplementGenerator
import ASEP1DLineCylinderPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labOccReal (η:ℤ→Bool) (x:ℤ):ℝ:=if η x then 1 else 0
theorem labOccReal_measurable (x:ℤ):Measurable (fun η:ℤ→Bool=>labOccReal η x):=
  (measurable_of_countable (fun b:Bool=>if b then (1:ℝ) else 0)).comp (measurable_pi_apply x)
theorem labOccReal_bound (η:ℤ→Bool) (x:ℤ):|labOccReal η x|≤1:=by unfold labOccReal;split_ifs <;> norm_num
theorem labSwapGateIdentity (η:ℤ→Bool) (u z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ):
    F (labArrowUpdate η u z)-F η=
    (if η u=true∧η (u+z)=false then F (η∘Equiv.swap u (u+z)) else 0)-
    (if η u=true∧η (u+z)=false then F η else 0):=by
  unfold labArrowUpdate
  split_ifs with h
  · congr 2
    funext x
    unfold ordinaryJump
    simp only [Function.comp_apply]
    by_cases h1:x=u
    · subst x
      have hne:u≠u+z:=by omega
      simp [hne,Equiv.swap_apply_left,h.2]
    · by_cases h2:x=u+z
      · subst x;simp [Equiv.swap_apply_right,h.1]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2];simp [h1,h2]
  · ring
theorem labArrowIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ)
    (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,F (labArrowUpdate η u z)-F η ∂palmMeasure ρ hρ hρ1)=
      ∫η,F η*(labOccReal η (u+z)-labOccReal η u) ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let e:=Equiv.swap u (u+z)
  let A:=fun η:ℤ→Bool=>if η u=true∧η (u+z)=false then F η else 0
  let B:=fun η:ℤ→Bool=>if η u=false∧η (u+z)=true then F η else 0
  have hmA:Measurable A:=by
    apply Measurable.ite
    · exact ((show Measurable (fun η:ℤ→Bool=>η u) from measurable_pi_apply u) (measurableSet_singleton true)).inter ((show Measurable (fun η:ℤ→Bool=>η (u+z)) from measurable_pi_apply (u+z)) (measurableSet_singleton false))
    · exact hM
    · exact measurable_const
  have hmB:Measurable B:=by
    apply Measurable.ite
    · exact ((show Measurable (fun η:ℤ→Bool=>η u) from measurable_pi_apply u) (measurableSet_singleton false)).inter ((show Measurable (fun η:ℤ→Bool=>η (u+z)) from measurable_pi_apply (u+z)) (measurableSet_singleton true))
    · exact hM
    · exact measurable_const
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hIA:Integrable A μ:=Integrable.of_bound hmA.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by unfold A;split_ifs;rw [Real.norm_eq_abs];exact hC _;simp [hC0])
  have hIB:Integrable B μ:=Integrable.of_bound hmB.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by unfold B;split_ifs;rw [Real.norm_eq_abs];exact hC _;simp [hC0])
  have hMP:MeasurePreserving (fun η:ℤ→Bool=>η∘e) μ μ:=⟨linePermutation_measurable e,linePermutation_preservesPalm ρ hρ hρ1 e⟩
  have hE:∀η:ℤ→Bool,B (η∘e)=(if η u=true∧η (u+z)=false then F (η∘e) else 0):=by
    intro η;unfold B e
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,and_comm]
  have hI:Integrable (fun η:ℤ→Bool=>B (η∘e)) μ:=Integrable.of_bound (hmB.comp (linePermutation_measurable e)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by unfold B;split_ifs;rw [Real.norm_eq_abs];exact hC _;simp [hC0])
  simp_rw [labSwapGateIdentity _ u z hz F]
  change (∫η,(if η u=true∧η (u+z)=false then F (η∘e) else 0)-A η∂μ)=_
  simp_rw [←hE]
  change (∫η,B (η∘e)-A η∂μ)=_
  rw [integral_sub hI hIA,←integral_map (linePermutation_measurable e).aemeasurable hmB.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e,←integral_sub hIB hIA]
  apply integral_congr_ae;apply Eventually.of_forall;intro η
  unfold A B labOccReal
  cases hu:η u <;> cases hv:η (u+z) <;> simp [hu,hv]
#print axioms labOccReal_measurable
#print axioms labOccReal_bound
#print axioms labSwapGateIdentity
#print axioms labArrowIntegral
end
end ASEP1D
