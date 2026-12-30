import ASEP1DGenericCharacteristicProbTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem initialCenteredSum_measurable (ρ:ℝ) (V:Finset ℤ):Measurable (fun η=>∑x∈V,labCenteredOcc ρ η x):=
  Finset.measurable_sum _ fun x _=>labCenteredOcc_measurable ρ x
theorem initialCenteredSum_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (η:ℤ→Bool):
    |∑x∈V,labCenteredOcc ρ η x|≤(V.card:ℝ):=by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (fun x (hx:x∈V)=>labCenteredOcc_bound ρ hρ hρ1 η x)
theorem initialCenteredSum_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ):
    (∫η,∑x∈V,labCenteredOcc ρ η x∂palmMeasure ρ hρ hρ1)=0:=by
  have hI(x:ℤ):Integrable (fun η=>labCenteredOcc ρ η x) (palmMeasure ρ hρ hρ1):=Integrable.of_bound (labCenteredOcc_measurable ρ x).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun η=>by simpa [Real.norm_eq_abs] using labCenteredOcc_bound ρ hρ hρ1 η x)
  rw [integral_finset_sum _ (fun x _=>hI x)]
  simp_rw [labCenteredOcc_mean,Finset.sum_const_zero]
theorem initialCenteredSum_fourth (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ):
    (∫η,(∑x∈V,labCenteredOcc ρ η x)^4∂palmMeasure ρ hρ hρ1)≤3*(V.card:ℝ)^2:=by
  let μ:=palmMeasure ρ hρ hρ1
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    let F:=fun η=>∑y∈V,labCenteredOcc ρ η y
    let G:=fun η=>labCenteredOcc ρ η x
    have hF:Measurable F:=initialCenteredSum_measurable ρ V
    have hG:Measurable G:=labCenteredOcc_measurable ρ x
    have hB:∀η,|F η|≤(V.card:ℝ):=initialCenteredSum_bound ρ hρ hρ1 V
    have hG1:∀η,|G η|≤1:=fun η=>labCenteredOcc_bound ρ hρ hρ1 η x
    have hFS:orderCylinderSupport V F:=by
      intro η ξ he
      unfold F
      apply Finset.sum_congr rfl
      intro y hy
      unfold labCenteredOcc labOccReal
      rw [he y hy]
    have hGS:orderCylinderSupport ({x}:Finset ℤ) G:=labCenteredOcc_support ρ x
    have hdis:Disjoint V ({x}:Finset ℤ):=by simp [hx]
    have HI:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hF hG hFS hGS
    have hCross (i j:ℕ):(∫η,F η^i*G η^j∂μ)=(∫η,F η^i∂μ)*(∫η,G η^j∂μ):=by
      have h1:Measurable (fun z:ℝ=>z^i):=measurable_id.pow_const _
      have h2:Measurable (fun z:ℝ=>z^j):=measurable_id.pow_const _
      exact indepFun_integral_mul_real μ _ _ (hF.pow_const _) (hG.pow_const _) (HI.comp h1 h2)
    have hI(i j:ℕ):Integrable (fun η=>F η^i*G η^j) μ:=by
      apply Integrable.of_bound ((hF.pow_const i).mul (hG.pow_const j)).stronglyMeasurable.aestronglyMeasurable ((V.card:ℝ)^i)
      exact Eventually.of_forall fun η=>by
        rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB η) i) (pow_le_pow_left₀ (abs_nonneg _) (hG1 η) j) (pow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq (by rw [one_pow,mul_one])
    have hF4:Integrable (fun η=>F η^4) μ:=by simpa using hI 4 0
    have hG4:Integrable (fun η=>G η^4) μ:=by simpa using hI 0 4
    have hFmean:(∫η,F η∂μ)=0:=initialCenteredSum_mean ρ hρ hρ1 V
    have hGmean:(∫η,G η∂μ)=0:=labCenteredOcc_mean ρ hρ hρ1 x
    have hFsq:(∫η,F η^2∂μ)≤(V.card:ℝ):=by
      have H:=labLinearCenteredVariance ρ hρ hρ1 V (fun _=>1)
      simp at H
      change (∫η,F η^2∂μ)=ρ*(1-ρ)*(V.card:ℝ) at H
      rw [H]
      have h:ρ*(1-ρ)≤1:=by nlinarith
      simpa using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) V.card)
    have hGsq:(∫η,G η^2∂μ)=ρ*(1-ρ):=labCenteredOcc_sq_mean ρ hρ hρ1 x
    have hG4B:(∫η,G η^4∂μ)≤1:=by
      have H:=integral_mono hG4 (integrable_const (1:ℝ)) (fun η=>by
        have H:=pow_le_pow_left₀ (abs_nonneg (G η)) (hG1 η) 4
        have e:|G η|^4=(G η)^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
        rw [e,one_pow] at H
        exact H)
      simpa using H
    have E:(∫η,(F η+G η)^4∂μ)=
      (∫η,F η^4∂μ)+4*(∫η,F η^3*G η∂μ)+6*(∫η,F η^2*G η^2∂μ)+4*(∫η,F η*G η^3∂μ)+(∫η,G η^4∂μ):=by
      simp_rw [show ∀η,(F η+G η)^4=F η^4+4*(F η^3*G η)+6*(F η^2*G η^2)+4*(F η*G η^3)+G η^4 by intro η;ring]
      have h1:Integrable (fun η=>4*(F η^3*G η)) μ:=by simpa using (hI 3 1).const_mul 4
      have h2:Integrable (fun η=>6*(F η^2*G η^2)) μ:=(hI 2 2).const_mul 6
      have h3:Integrable (fun η=>4*(F η*G η^3)) μ:=by simpa using (hI 1 3).const_mul 4
      have J4:=integral_add (((hF4.add h1).add h2).add h3) hG4
      have J3:=integral_add ((hF4.add h1).add h2) h3
      have J2:=integral_add (hF4.add h1) h2
      have J1:=integral_add hF4 h1
      simp only [Pi.add_apply] at J4 J3 J2 J1
      rw [J4,J3,J2,J1,integral_const_mul,integral_const_mul,integral_const_mul]
    have hC1:(∫η,F η^3*G η∂μ)=0:=by simpa [hGmean] using hCross 3 1
    have hC2:(∫η,F η*G η^3∂μ)=0:=by simpa [hFmean] using hCross 1 3
    have hC3:(∫η,F η^2*G η^2∂μ)≤(V.card:ℝ):=by
      rw [hCross 2 2,hGsq]
      have hF0:0≤(∫η,F η^2∂μ):=integral_nonneg fun η=>sq_nonneg _
      have hG0:0≤ρ*(1-ρ):=mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)
      have hG2:ρ*(1-ρ)≤1:=by nlinarith
      exact (mul_le_mul_of_nonneg_left hG2 hF0).trans (by simpa using hFsq)
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    simp_rw [Finset.sum_insert hx]
    change (∫η,(G η+F η)^4∂μ)≤_
    simp_rw [add_comm (G _) (F _)]
    change (∫η,(F η+G η)^4∂μ)≤_
    rw [E,hC1,hC2]
    change (∫η,F η^4∂μ)≤_ at ih
    nlinarith
#print axioms initialCenteredSum_measurable
#print axioms initialCenteredSum_bound
#print axioms initialCenteredSum_mean
#print axioms initialCenteredSum_fourth
end
end ASEP1D
