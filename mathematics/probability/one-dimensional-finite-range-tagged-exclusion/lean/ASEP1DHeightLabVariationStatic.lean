import ASEP1DHeightNonnegLabMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightLabSwap_absBound (F:(ℤ→Bool)→ℝ) (hF:∀η,0≤F η) (η:ℤ→Bool) (u z:ℤ) (hz:z≠0):
    |F (labArrowUpdate η u z)-F η|≤F (η∘Equiv.swap u (u+z))+F η:=by
  rw [labSwapGateIdentity η u z hz F]
  split_ifs
  · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hF _),abs_of_nonneg (hF _)])
  · rw [sub_self,abs_zero]
    exact add_nonneg (hF _) (hF _)
theorem heightLabSwap_absMeanBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (hF:∀η,0≤F η∧F η≤1) (u z:ℤ) (hz:z≠0):
    (∫η,|F (labArrowUpdate η u z)-F η|∂palmMeasure ρ hρ hρ1)≤2*(∫η,F η∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  let G:=fun η:ℤ→Bool=>F (η∘Equiv.swap u (u+z))
  have hG:Measurable G:=hM.comp (linePermutation_measurable _)
  have hIF:Integrable F μ:=Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF η).1];exact (hF η).2)
  have hIG:Integrable G μ:=Integrable.of_bound hG.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by unfold G;rw [Real.norm_eq_abs,abs_of_nonneg (hF _).1];exact (hF _).2)
  have hI:Integrable (fun η=>|F (labArrowUpdate η u z)-F η|) μ:=Integrable.of_bound
    (continuous_abs.measurable.comp ((hM.comp (labArrowUpdate_measurable u z)).sub hM)).stronglyMeasurable.aestronglyMeasurable 2 (Eventually.of_forall fun η=>by
      rw [Real.norm_eq_abs,abs_abs]
      exact (heightLabSwap_absBound F (fun η=>(hF η).1) η u z hz).trans (by linarith [(hF (η∘Equiv.swap u (u+z))).2,(hF η).2]))
  have H:=integral_mono hI (hIG.add hIF) (fun η=>heightLabSwap_absBound F (fun η=>(hF η).1) η u z hz)
  have he:(∫η,G η∂μ)=∫η,F η∂μ:=by
    unfold G μ
    rw [←integral_map (linePermutation_measurable (Equiv.swap u (u+z))).aemeasurable hM.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1]
  change (∫η,|F (labArrowUpdate η u z)-F η|∂μ)≤∫η,G η+F η∂μ at H
  rw [integral_add hIG hIF,he] at H
  linarith
def heightLabVariationRate (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ):ℝ:=
  (∑i:{z:Site//z∈embeddedSupport S},p i.val.1)*((Finset.Icc (-(R+L)) (R+L)).card:ℝ)
theorem heightLabVariationRate_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ)
    (F:(ℤ→Bool)→ℝ) (hF:∀η,0≤F η∧F η≤1) (η:ℤ→Bool):
    0≤labTransformedGenerator S p F abs R L η ∧ labTransformedGenerator S p F abs R L η≤2*heightLabVariationRate S p R L:=by
  unfold labTransformedGenerator heightLabVariationRate
  constructor
  · exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun u _=>mul_nonneg (hp _) (abs_nonneg _)
  · rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ ∑_u∈Finset.Icc (-(R+L)) (R+L),p i.val.1*2:=by
        apply Finset.sum_le_sum
        intro u hu
        apply mul_le_mul_of_nonneg_left _ (hp _)
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hF _).1,abs_of_nonneg (hF _).1];linarith [(hF (labArrowUpdate η u i.val.1)).2,(hF η).2])
      _ = _:=by rw [Finset.sum_const,nsmul_eq_mul];ring
theorem heightLabVariation_staticMean (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (hF:∀η,0≤F η∧F η≤1):
    (∫η,labTransformedGenerator S p F abs R L η∂palmMeasure ρ hρ hρ1)≤
      2*heightLabVariationRate S p R L*(∫η,F η∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  have HI(u z:ℤ):Integrable (fun η=>p z*|F (labArrowUpdate η u z)-F η|) μ:=by
    apply Integrable.of_bound (measurable_const.mul (continuous_abs.measurable.comp ((hM.comp (labArrowUpdate_measurable u z)).sub hM))).stronglyMeasurable.aestronglyMeasurable (2*p z)
    exact Eventually.of_forall fun η=>by
      change ‖p z*|F (labArrowUpdate η u z)-F η|‖≤2*p z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp _) (abs_nonneg _))]
      rw [mul_comm 2 (p z)]
      apply mul_le_mul_of_nonneg_left _ (hp _)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hF _).1,abs_of_nonneg (hF _).1];linarith [(hF (labArrowUpdate η u z)).2,(hF η).2])
  unfold labTransformedGenerator heightLabVariationRate
  rw [integral_finset_sum _ (fun i hi=>integrable_finset_sum _ fun u hu=>HI u i.val.1)]
  calc
    _≤∑i:{z:Site//z∈embeddedSupport S},∑u∈Finset.Icc (-(R+L)) (R+L),p i.val.1*(2*(∫η,F η∂μ)):=by
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_finset_sum _ (fun u hu=>HI u i.val.1)]
      apply Finset.sum_le_sum
      intro u hu
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hp _)
      exact heightLabSwap_absMeanBound ρ hρ hρ1 F hM hF u i.val.1 (fun he=>hS (he ▸ embeddedDirection_mem S i))
    _=_:=by
      simp_rw [Finset.sum_const,nsmul_eq_mul]
      rw [←Finset.mul_sum,←Finset.sum_mul]
      unfold μ
      ring
#print axioms heightLabVariationRate_bound
#print axioms heightLabVariation_staticMean
end
end ASEP1D
