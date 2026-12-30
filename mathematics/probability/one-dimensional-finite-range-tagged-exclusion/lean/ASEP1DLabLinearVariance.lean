import ASEP1DActualHeightSpatial
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labCenteredOcc_product_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x y:ℤ):
    (∫η,labCenteredOcc ρ η x*labCenteredOcc ρ η y ∂palmMeasure ρ hρ hρ1)=
      if x=y then ρ*(1-ρ) else 0:=by
  split_ifs with h
  · subst y
    simp_rw [←pow_two]
    exact labCenteredOcc_sq_mean ρ hρ hρ1 x
  · let F:=fun η=>labCenteredOcc ρ η x
    let G:=fun η=>labCenteredOcc ρ η y
    have hF:Measurable F:=labCenteredOcc_measurable ρ x
    have hG:Measurable G:=labCenteredOcc_measurable ρ y
    have hdis:Disjoint ({x}:Finset ℤ) {y}:=by simp [Ne.symm h]
    have H:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hF hG (labCenteredOcc_support ρ x) (labCenteredOcc_support ρ y)
    change (∫η,F η*G η∂palmMeasure ρ hρ hρ1)=0
    rw [indepFun_integral_mul_real _ F G hF hG H]
    unfold F
    rw [labCenteredOcc_mean ρ hρ hρ1 x,zero_mul]
theorem labLinearCenteredVariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (w:ℤ→ℝ):
    (∫η,(∑x∈V,w x*labCenteredOcc ρ η x)^2∂palmMeasure ρ hρ hρ1)=
      ρ*(1-ρ)*(∑x∈V,(w x)^2):=by
  let f:=fun (x:ℤ) η=>w x*labCenteredOcc ρ η x
  let μ:=palmMeasure ρ hρ hρ1
  have hf(x:ℤ):Measurable (f x):=measurable_const.mul (labCenteredOcc_measurable ρ x)
  have hB(x:ℤ)(η:ℤ→Bool):|f x η|≤|w x|:=by
    unfold f
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (labCenteredOcc_bound ρ hρ hρ1 η x)
  have hI(x y:ℤ):Integrable (fun η=>f x η*f y η) μ:=by
    apply Integrable.of_bound ((hf x).mul (hf y)).stronglyMeasurable.aestronglyMeasurable (|w x| * |w y|)
    exact Eventually.of_forall fun η=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hB x η) (hB y η) (abs_nonneg _) (abs_nonneg _)
  have he:(fun η=>(∑x∈V,f x η)^2)=(fun η=>∑x∈V,∑y∈V,f x η*f y η):=by
    funext η
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
  change (∫η,(∑x∈V,f x η)^2∂μ)=_
  rw [he,integral_finset_sum _ (fun x hx=>integrable_finset_sum _ fun y hy=>hI x y)]
  have H(x:ℤ)(hx:x∈V):(∫η,∑y∈V,f x η*f y η∂μ)=ρ*(1-ρ)*(w x)^2:=by
    rw [integral_finset_sum _ (fun y hy=>hI x y)]
    have h(y:ℤ):(∫η,f x η*f y η∂μ)=if x=y then ρ*(1-ρ)*(w x)^2 else 0:=by
      rw [show (fun η=>f x η*f y η)=(fun η=>(w x*w y)*(labCenteredOcc ρ η x*labCenteredOcc ρ η y)) from by funext η;unfold f;ring,
        integral_const_mul,labCenteredOcc_product_mean ρ hρ hρ1 x y]
      split_ifs with h
      · subst y;ring
      · ring
    simp_rw [h]
    simp [hx,eq_comm]
  rw [Finset.sum_congr rfl H,Finset.mul_sum]
theorem labParticleLinearCenteredSqBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (V:Finset ℤ) (w:ℤ→ℝ):
    ρ*(∫a,(∑x∈V,w x*labCenteredOcc ρ (actualLabOccupation S a t) x)^2∂pathLaw S ρ hρ hρ1 p hp)≤ρ*(1-ρ)*(∑x∈V,(w x)^2):=by
  let F:=fun η=>∑x∈V,w x*labCenteredOcc ρ η x
  have hF:Measurable F:=Finset.measurable_sum _ fun x hx=>measurable_const.mul (labCenteredOcc_measurable ρ x)
  have hB:∀η,|F η|≤∑x∈V,|w x|:=by
    intro η
    unfold F
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro x hx
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (labCenteredOcc_bound ρ hρ hρ1 η x)
  exact (particleLab_stationarySqBound S hS hSym ρ hρ hρ1 p hp hpos t F hF _ hB).trans_eq (labLinearCenteredVariance ρ hρ hρ1 V w)
theorem actualHeightSpatial_terminalSqBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (x y:ℤ) (hxy:x≤y) (t:NNReal):
    ρ*(∫a,(actualCenteredHeight S ρ p a y t-actualCenteredHeight S ρ p a x t)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      ρ*(1-ρ)*((y:ℝ)-x):=by
  have he:(∫a,(actualCenteredHeight S ρ p a y t-actualCenteredHeight S ρ p a x t)^2∂pathLaw S ρ hρ hρ1 p hp)=
    ∫a,(∑r∈Finset.Ioc x y,labCenteredOcc ρ (actualLabOccupation S a t) r)^2∂pathLaw S ρ hρ hρ1 p hp:=by
    apply integral_congr_ae
    filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha x y hxy t,neg_sq]
  rw [he]
  have H:=labParticleLinearCenteredSqBound S hS hSym ρ hρ hρ1 p hp hpos t (Finset.Ioc x y) (fun _=>1)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Int.card_Ioc] at H
  rw [show ((y-x).toNat:ℝ)=(y:ℝ)-(x:ℝ) by exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hxy))] at H
  exact H
#print axioms labCenteredOcc_product_mean
#print axioms labLinearCenteredVariance
#print axioms labParticleLinearCenteredSqBound
#print axioms actualHeightSpatial_terminalSqBound
end
end ASEP1D
