import ASEP1DLabSwapStationary
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labOutsidePairing_equal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R x y:ℤ) (hx:R < |x|) (hy:R < |y|)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F):
    (∫η,F η*labOccReal η x∂palmMeasure ρ hρ hρ1)=∫η,F η*labOccReal η y∂palmMeasure ρ hρ hρ1:=by
  let e:=Equiv.swap x y
  have H:(∫η,F (η∘e)*labOccReal (η∘e) x∂palmMeasure ρ hρ hρ1)=∫η,F η*labOccReal η x∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_map (linePermutation_measurable e).aemeasurable (hM.mul (labOccReal_measurable x)).aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  rw [←H]
  apply integral_congr_ae;apply Eventually.of_forall;intro η
  have hEF:F (η∘e)=F η:=by
    apply hF;intro u hu
    change η (Equiv.swap x y u)=η u
    rw [Equiv.swap_apply_of_ne_of_ne (by intro he;subst u;omega) (by intro he;subst u;omega)]
  change F (η∘e)*labOccReal (η∘e) x=F η*labOccReal η y
  rw [hEF]
  unfold labOccReal e
  simp only [Function.comp_apply,Equiv.swap_apply_left]
theorem labDirectionPairing_zero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R L z:ℤ) (hR:0≤R) (hL:0≤L) (hz:|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∑u∈Finset.Icc (-(R+L)) (R+L), ∫η,F η*(labOccReal η (u+z)-labOccReal η u)∂palmMeasure ρ hρ hρ1)=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  let A:=Finset.Icc (-(R+L)) (R+L)
  let G:=fun x=>∫η,F η*labOccReal η x ∂μ
  have hI(x:ℤ):Integrable (fun η=>F η*labOccReal η x) μ:=by
    apply Integrable.of_bound (hM.mul (labOccReal_measurable x)).stronglyMeasurable.aestronglyMeasurable C
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (labOccReal_bound η x) (abs_nonneg _)).trans (by simpa using hC η)
  have he(u:ℤ):(∫η,F η*(labOccReal η (u+z)-labOccReal η u)∂μ)=G (u+z)-G u:=by
    simp_rw [mul_sub]
    exact integral_sub (hI (u+z)) (hI u)
  change (∑u∈A,∫η,F η*(labOccReal η (u+z)-labOccReal η u)∂μ)=0
  rw [Finset.sum_congr rfl (fun u _=>he u),Finset.sum_sub_distrib]
  change (∑u∈A,G (u+z))-(∑u∈A,G u)=0
  let c:=G (R+L+1)
  let H:=fun x=>G x-c
  have hOutside:∀x,R < |x|→H x=0:=by
    intro x hx;unfold H c G
    rw [labOutsidePairing_equal ρ hρ hρ1 R x (R+L+1) hx (by rw [abs_of_nonneg (by omega)];omega) F hF hM,sub_self]
  have hSum:(∑u∈A,H (u+z))=∑u∈A,H u:=by
    have he:∑u∈A,H (u+z)=∑v∈A.image (fun u=>u+z),H v:=by
      rw [Finset.sum_image];intro a ha b hb h;change a+z=b+z at h;omega
    rw [he]
    apply Finset.sum_eq_of_zero_symmDiff
    · intro v hv hn
      apply hOutside
      by_contra! h
      exact hn (Finset.mem_Icc.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩)
    · intro v hv hn
      apply hOutside
      by_contra! h
      apply hn
      refine Finset.mem_image.mpr ⟨v-z,?_,by ring⟩
      apply Finset.mem_Icc.mpr
      have hu:=abs_le.mp h
      have hz':=abs_le.mp hz
      omega
  unfold H at hSum
  simp only [Finset.sum_sub_distrib,Finset.sum_const] at hSum
  linarith
theorem labEnvGenerator_invariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (R L:ℤ)
    (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∫η,labEnvGenerator S p R L F η∂palmMeasure ρ hρ hρ1=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  have hI (u z:ℤ):Integrable (fun η=>F (labArrowUpdate η u z)-F η) μ:=by
    apply Integrable.of_bound ((hM.comp (labArrowUpdate_measurable u z)).sub hM).stronglyMeasurable.aestronglyMeasurable (2*C)
    apply Eventually.of_forall;intro η
    rw [Real.norm_eq_abs]
    change |F (labArrowUpdate η u z)-F η|≤2*C
    exact (abs_sub _ _).trans (by linarith [hC (labArrowUpdate η u z),hC η])
  unfold labEnvGenerator
  rw [integral_finset_sum _ (fun z _=>(integrable_finset_sum _ (fun u _=>hI u z)).const_mul _)]
  apply Finset.sum_eq_zero;intro z hz
  rw [integral_const_mul,integral_finset_sum _ (fun u _=>hI u z)]
  congr 1
  rw [Finset.sum_congr rfl (fun u _=>labArrowIntegral ρ hρ hρ1 u z (fun he=>hS (he ▸ hz)) F hM C hC)]
  rw [labDirectionPairing_zero ρ hρ hρ1 R L z hR hL (hZ z hz) F hF hM C hC,mul_zero]
#print axioms labOutsidePairing_equal
#print axioms labDirectionPairing_zero
#print axioms labEnvGenerator_invariant
end
end ASEP1D
