import LuRowlettActualSignedJensen
open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

theorem expTwoErrorSmall (x:ℝ) : |Real.exp (2*x)-1|≤2*|x| *Real.exp (2*|x|) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))]
    have h := Real.add_one_le_exp (-2*x)
    have he:Real.exp (-2*x)*Real.exp (2*x)=1:=by rw [←Real.exp_add]; simp
    have hm:=mul_le_mul_of_nonneg_right h (Real.exp_nonneg (2*x))
    nlinarith only [he,hm]
  · have hs:Real.exp (2*x)≤1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos hx,abs_of_nonpos (sub_nonpos.mpr hs)]
    have h:=Real.add_one_le_exp (2*x)
    have hE:1≤Real.exp (2*(-x)):=Real.one_le_exp (by linarith)
    nlinarith only [h,mul_nonneg (show 0≤2*(-x) by linarith) (sub_nonneg.mpr hE)]

theorem expTwoErrorLarge (x:ℝ) : |Real.exp (2*x)-1|≤2*Real.exp (2*|x|) := by
  have h:Real.exp (2*x)≤Real.exp (2*|x|):=Real.exp_le_exp.mpr (by linarith only [le_abs_self x])
  have h1:1≤Real.exp (2*|x|):=Real.one_le_exp (by positivity)
  rw [sub_eq_add_neg]
  calc
    _ ≤ |Real.exp (2*x)|+|-(1:ℝ)|:=abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (Real.exp_nonneg _),abs_neg,abs_one]; linarith

def expErrorPower (p x:ℝ) := |Real.exp (2*x)-1|^p

theorem expErrorPowerSqrtBound (p:ℝ) (hp:1≤p) (x:ℝ) :
    expErrorPower p x≤2^p*Real.sqrt |x| *Real.exp (2*p*|x|) := by
  have hp0:0≤p:=by linarith
  by_cases hx0:x=0
  · subst x; simp [expErrorPower,Real.zero_rpow (show p≠0 by linarith)]
  by_cases hx:|x|≤1
  · have hxpos:0 < |x| :=abs_pos.mpr hx0
    have hpow:|x|^p≤Real.sqrt |x|:=by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hxpos hx (by linarith)
    unfold expErrorPower
    calc
      _ ≤ (2*|x| *Real.exp (2*|x|))^p:=Real.rpow_le_rpow (abs_nonneg _) (expTwoErrorSmall x) hp0
      _ = 2^p*|x|^p*Real.exp (2*p*|x|):=by
        rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),Real.mul_rpow (by norm_num) (abs_nonneg _),←Real.exp_mul]
        ring_nf
      _ ≤ _ :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)) (Real.exp_nonneg _)
  · have hx1:1≤Real.sqrt |x|:=by
      have hh:=Real.sqrt_le_sqrt (le_of_not_ge hx); rwa [Real.sqrt_one] at hh
    unfold expErrorPower
    calc
      _ ≤ (2*Real.exp (2*|x|))^p:=Real.rpow_le_rpow (abs_nonneg _) (expTwoErrorLarge x) hp0
      _ = 2^p*Real.exp (2*p*|x|):=by rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _),←Real.exp_mul]; ring_nf
      _ ≤ _ :=by
        have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 (Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) p)) (Real.exp_nonneg (2*p*|x|))
        rwa [mul_one] at h

theorem expErrorPowerDominant (p:ℝ) (hp:1≤p) (δ:ℝ) (hδ:0<δ) (x:ℝ) :
    expErrorPower p x≤2^p*(|x|/δ+δ*Real.exp (4*p*|x|)) := by
  have hs:Real.sqrt |x| ^2=|x|:=Real.sq_sqrt (abs_nonneg _)
  have he:Real.exp (2*p*|x|)^2=Real.exp (4*p*|x|):=by rw [pow_two,←Real.exp_add]; ring_nf
  have hsq:=sq_nonneg (Real.sqrt |x|-δ*Real.exp (2*p*|x|))
  have hpos:0≤δ*Real.sqrt |x| *Real.exp (2*p*|x|):=by positivity
  have hle:Real.sqrt |x| *Real.exp (2*p*|x|)≤|x|/δ+δ*Real.exp (4*p*|x|) := by
    calc
      _ ≤ (|x|+δ^2*Real.exp (4*p*|x|) )/δ := by
        apply (le_div_iff₀ hδ).2
        nlinarith only [hs,he,hsq,hpos]
      _ = _ := by field_simp [hδ.ne']

  calc
    _ ≤ 2^p*Real.sqrt |x| *Real.exp (2*p*|x|):=expErrorPowerSqrtBound p hp x
    _ = 2^p*(Real.sqrt |x| *Real.exp (2*p*|x|)):=by ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num) _)

theorem signedNearFieldLpEstimate (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) (p:ℝ) (hp:1≤p)
    (hsmall:4*p*variationMass ν≤1) (δ:ℝ) (hδ:0<δ) :
    IntegrableOn (fun w=>expErrorPower p (signedKernelPotential ν w)) annulus volume ∧
      (∫ w in annulus,expErrorPower p (signedKernelPotential ν w))≤
        2^p*(kernelIntegralBound*variationMass ν/δ+δ*kernelIntegralBound) := by
  let V:=signedKernelPotential ν
  let C:=kernelIntegralBound
  have hV:=signedKernelPotentialIntegrable ν hν
  obtain ⟨hE,hEbound⟩:=signedKernelExpUniform ν hν (4*p) (by positivity) hsmall
  let g:=fun w=>2^p*(|V w|/δ+δ*Real.exp (4*p*|V w|))
  have hg:IntegrableOn g annulus volume:=((hV.abs.div_const δ).add (hE.const_mul δ)).const_mul (2^p)
  have hfmeas:AEStronglyMeasurable (fun w=>expErrorPower p (V w)) annulusMeasure :=
    (show Continuous (fun x=>expErrorPower p x) from by unfold expErrorPower; exact (Real.continuous_rpow_const (by linarith)).comp ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).abs).comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hbound:∀ᵐ w∂annulusMeasure,expErrorPower p (V w)≤g w := Filter.Eventually.of_forall (fun w=>expErrorPowerDominant p hp δ hδ (V w))
  have hf:IntegrableOn (fun w=>expErrorPower p (V w)) annulus volume := hg.mono' hfmeas (hbound.mono (fun w hw=>by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤expErrorPower p (V w) from Real.rpow_nonneg (abs_nonneg _) _)]; exact hw))
  refine ⟨hf,?_⟩
  apply (integral_mono_ae hf hg hbound).trans
  change (∫ w,2^p*(|V w|/δ+δ*Real.exp (4*p*|V w|)) ∂annulusMeasure)≤_
  rw [integral_const_mul,integral_add (hV.abs.div_const δ) (hE.const_mul δ),integral_div,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (signedKernelPotentialAbsIntegralBound ν hν) hδ.le) (mul_le_mul_of_nonneg_left hEbound hδ.le)) (Real.rpow_nonneg (by norm_num) _)

#print axioms expErrorPowerSqrtBound
#print axioms expErrorPowerDominant
#print axioms signedNearFieldLpEstimate
end LuRowlettLogPotential
