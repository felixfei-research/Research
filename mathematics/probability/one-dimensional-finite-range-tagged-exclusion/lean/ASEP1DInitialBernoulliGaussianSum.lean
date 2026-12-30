import ASEP1DInitialBernoulliTaylor
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem finiteContractiveProductDistance {ι:Type*} [DecidableEq ι] (V:Finset ι) (f g:ι→ℂ)
    (hf:∀i∈V,‖f i‖≤1) (hg:∀i∈V,‖g i‖≤1):
    ‖(∏i∈V,f i)-(∏i∈V,g i)‖≤∑i∈V,‖f i-g i‖:=by
  induction V using Finset.induction_on with
  | empty=>simp
  | @insert i V hi ih=>
    have hfV:∀i∈V,‖f i‖≤1:=fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hgV:∀i∈V,‖g i‖≤1:=fun j hj=>hg j (Finset.mem_insert_of_mem hj)
    have hP:‖∏j∈V,g j‖≤1:=(Finset.norm_prod_le _ _).trans (Finset.prod_le_one (fun j _=>norm_nonneg _) hgV)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,show f i*(∏j∈V,f j)-g i*(∏j∈V,g j)=f i*((∏j∈V,f j)-(∏j∈V,g j))+(f i-g i)*(∏j∈V,g j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h1:=mul_le_mul (hf i (Finset.mem_insert_self _ _)) (ih hfV hgV) (norm_nonneg _) (by norm_num:0≤(1:ℝ))
    have h2:=mul_le_mul_of_nonneg_left hP (norm_nonneg (f i-g i))
    linarith
theorem initialBernoulliGaussianSum_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (w:ℤ→ℝ) (hw:∀x∈V,|w x|≤1):
    ‖(∫η,asepCharacteristicPhase (∑x∈V,w x*labCenteredOcc ρ η x)∂palmMeasure ρ hρ hρ1)-
       (Real.exp (-(ρ*(1-ρ)/2)*(∑x∈V,(w x)^2)):ℂ)‖≤5*(∑x∈V,|w x|^3):=by
  rw [initialBernoulliChar_product]
  let f:=fun x=>initialBernoulliChar ρ hρ hρ1 x (w x)
  let g:=fun x=>(Real.exp (-(ρ*(1-ρ)*(w x)^2/2)):ℂ)
  have hg:∀x∈V,‖g x‖≤1:=by
    intro x hx
    unfold g
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    have H:0≤ρ*(1-ρ)*(w x)^2/2:=div_nonneg (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)) (sq_nonneg _)) (by norm_num)
    exact (Real.exp_le_exp.mpr (show -(ρ*(1-ρ)*(w x)^2/2)≤0 by linarith)).trans_eq Real.exp_zero
  have hF:=finiteContractiveProductDistance V f g (fun x _=>initialBernoulliChar_norm ρ hρ hρ1 x (w x)) hg
  have hT:=Finset.sum_le_sum fun x hx=>initialBernoulliChar_gaussian ρ hρ hρ1 x (w x) (hw x hx)
  rw [←Finset.mul_sum] at hT
  have hG:(∏x∈V,g x)=(Real.exp (-(ρ*(1-ρ)/2)*(∑x∈V,(w x)^2)):ℂ):=by
    unfold g
    rw [←Complex.ofReal_prod,←Real.exp_sum]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  change ‖(∏x∈V,f x)-_‖≤_
  rw [←hG]
  exact hF.trans hT
#print axioms finiteContractiveProductDistance
#print axioms initialBernoulliGaussianSum_bound
end
end ASEP1D
