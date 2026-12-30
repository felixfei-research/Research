import ASEP1DLabCurrentFluxExpansion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labCenteredExp_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (l:ℝ):
    Integrable (fun η=>Real.exp (l*(∑x∈V,labCenteredOcc ρ η x))) (palmMeasure ρ hρ hρ1):=by
  have hM:Measurable (fun η=>Real.exp (l*(∑x∈V,labCenteredOcc ρ η x))):=
    Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun x _=>labCenteredOcc_measurable ρ x))
  apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable (Real.exp (|l| * (V.card:ℝ)))
  exact Eventually.of_forall fun η=>by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    calc
      _≤|l*(∑x∈V,labCenteredOcc ρ η x)|:=le_abs_self _
      _=|l| * |∑x∈V,labCenteredOcc ρ η x|:=abs_mul _ _
      _≤|l| * (∑x∈V,|labCenteredOcc ρ η x|):=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _≤|l| * (V.card:ℝ):=by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa using Finset.sum_le_sum (fun x (hx:x∈V)=>labCenteredOcc_bound ρ hρ hρ1 η x)
theorem labCenteredExp_single (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ) (l:ℝ) (hl:|l|≤1):
    (∫η,Real.exp (l*labCenteredOcc ρ η x)∂palmMeasure ρ hρ hρ1)≤Real.exp (l^2):=by
  let μ:=palmMeasure ρ hρ hρ1
  have hf:Integrable (fun η=>Real.exp (l*labCenteredOcc ρ η x)) μ:=by
    simpa using labCenteredExp_integrable ρ hρ hρ1 {x} l
  have hX:Integrable (fun η=>labCenteredOcc ρ η x) μ:=by
    apply Integrable.of_bound (labCenteredOcc_measurable ρ x).stronglyMeasurable.aestronglyMeasurable 1
    exact Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact labCenteredOcc_bound ρ hρ hρ1 η x
  have hB:∀η,Real.exp (l*labCenteredOcc ρ η x)≤(1+l*labCenteredOcc ρ η x)+l^2:=by
    intro η
    have ha:|l*labCenteredOcc ρ η x|≤1:=by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg l) (labCenteredOcc_bound ρ hρ hρ1 η x)).trans hl
    have hh:=Real.abs_exp_sub_one_sub_id_le ha
    have hxx:(l*labCenteredOcc ρ η x)^2≤l^2:=by
      rw [←sq_abs (l*labCenteredOcc ρ η x),abs_mul,←sq_abs l]
      exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mpr (mul_le_of_le_one_right (abs_nonneg _) (labCenteredOcc_bound ρ hρ hρ1 η x))
    linarith only [le_abs_self (Real.exp (l*labCenteredOcc ρ η x)-1-l*labCenteredOcc ρ η x),hh,hxx]
  calc
    _≤∫η,(1+l*labCenteredOcc ρ η x)+l^2∂μ:=integral_mono hf (((integrable_const 1).add (hX.const_mul l)).add (integrable_const _)) hB
    _=1+l^2:=by
      let f: (ℤ→Bool)→ℝ:=fun _=>1
      let g: (ℤ→Bool)→ℝ:=fun η=>l*labCenteredOcc ρ η x
      let c: (ℤ→Bool)→ℝ:=fun _=>l^2
      have hf':Integrable f μ:=integrable_const _
      have hg':Integrable g μ:=hX.const_mul _
      have hc':Integrable c μ:=integrable_const _
      change (∫η,((f+g)+c) η∂μ)=_
      have he:(∫η,((f+g)+c) η∂μ)=(∫η,(f+g) η∂μ)+∫η,c η∂μ:=integral_add (hf'.add hg') hc'
      rw [he]
      have he2:(∫η,(f+g) η∂μ)=(∫η,f η∂μ)+∫η,g η∂μ:=integral_add hf' hg'
      rw [he2]
      unfold f g c
      rw [integral_const,integral_const_mul,labCenteredOcc_mean ρ hρ hρ1 x,integral_const]
      rw [show μ.real Set.univ=1 by unfold μ Measure.real;simp]
      simp
    _≤_:=by linarith [Real.add_one_le_exp (l^2)]
theorem labCenteredExp_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (l:ℝ) (hl:|l|≤1):
    (∫η,Real.exp (l*(∑x∈V,labCenteredOcc ρ η x))∂palmMeasure ρ hρ hρ1)≤Real.exp ((V.card:ℝ)*l^2):=by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    let F:=fun η=>Real.exp (l*labCenteredOcc ρ η x)
    let G:=fun η=>Real.exp (l*(∑y∈V,labCenteredOcc ρ η y))
    have hFM:Measurable F:=Real.continuous_exp.measurable.comp (measurable_const.mul (labCenteredOcc_measurable ρ x))
    have hGM:Measurable G:=Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun y _=>labCenteredOcc_measurable ρ y))
    have hFS:orderCylinderSupport ({x}:Finset ℤ) F:=by
      intro η ξ he
      unfold F labCenteredOcc labOccReal
      rw [he x (by simp)]
    have hGS:orderCylinderSupport V G:=by
      intro η ξ he
      unfold G
      congr 2
      apply Finset.sum_congr rfl
      intro y hy
      unfold labCenteredOcc labOccReal
      rw [he y hy]
    have hdis:Disjoint ({x}:Finset ℤ) V:=by simp [hx]
    have HI:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hFM hGM hFS hGS
    simp_rw [Finset.sum_insert hx,mul_add,Real.exp_add]
    change (∫η,F η*G η∂palmMeasure ρ hρ hρ1)≤_
    rw [indepFun_integral_mul_real _ F G hFM hGM HI,Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,mul_comm (Real.exp ((V.card:ℝ)*l^2))]
    exact mul_le_mul (labCenteredExp_single ρ hρ hρ1 x l hl) ih (integral_nonneg fun η=>Real.exp_nonneg _) (Real.exp_nonneg _)
#print axioms labCenteredExp_integrable
#print axioms labCenteredExp_single
#print axioms labCenteredExp_product
end
end ASEP1D
