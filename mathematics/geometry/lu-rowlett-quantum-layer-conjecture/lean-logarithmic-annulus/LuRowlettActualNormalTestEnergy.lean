import LuRowlettActualAnnularSobolevTransfer
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def weightedNormalTestMass (a n φ:ℂ→ℝ) (s:ℝ) :=
  s^2*(∫ w in annulus,a w*(n w*φ w)^2)

def weightedNormalTestGradient (n nx ny φ dx dy:ℂ→ℝ) :=
  ∫ w in annulus,(nx w*φ w+n w*dx w)^2+(ny w*φ w+n w*dy w)^2

theorem normalTestEnergyBound (a n nx ny φ dx dy:ℂ→ℝ) (s B:ℝ)
    (ha:Measurable a) (hn:Measurable n) (hnx:Measurable nx) (hny:Measurable ny)
    (hφ:AEStronglyMeasurable φ annulusMeasure)
    (hdx:AEStronglyMeasurable dx annulusMeasure) (hdy:AEStronglyMeasurable dy annulusMeasure)
    (ha0:∀ᵐ w∂annulusMeasure,0≤a w)
    (hn1:∀ᵐ w∂annulusMeasure,|n w|≤1)
    (hnD:∀ᵐ w∂annulusMeasure,(nx w)^2+(ny w)^2≤B^2*s^2*a w)
    (hA:IntegrableOn (fun w=>a w*(φ w)^2) annulus volume)
    (hDx:IntegrableOn (fun w=>(dx w)^2) annulus volume)
    (hDy:IntegrableOn (fun w=>(dy w)^2) annulus volume) :
    IntegrableOn (fun w=>a w*(n w*φ w)^2) annulus volume ∧
    IntegrableOn (fun w=>(nx w*φ w+n w*dx w)^2+(ny w*φ w+n w*dy w)^2) annulus volume ∧
    weightedNormalTestMass a n φ s+weightedNormalTestGradient n nx ny φ dx dy≤
      2*((∫ w in annulus,(dx w)^2)+(∫ w in annulus,(dy w)^2))+
        (1+2*B^2)*s^2*(∫ w in annulus,a w*(φ w)^2) := by
  have hmA:∀ᵐ w∂annulusMeasure,a w*(n w*φ w)^2≤a w*(φ w)^2:=by
    filter_upwards [ha0,hn1] with w haw hnw
    have hb:(n w)^2≤1:=by
      rw [←sq_abs (n w)]
      nlinarith [mul_le_mul hnw hnw (abs_nonneg (n w)) zero_le_one]
    have h:=mul_le_mul_of_nonneg_right hb (mul_nonneg haw (sq_nonneg (φ w)))
    nlinarith only [h]
  have hmI:IntegrableOn (fun w=>a w*(n w*φ w)^2) annulus volume:=hA.mono'
    (ha.aestronglyMeasurable.mul ((continuous_id.pow 2).comp_aestronglyMeasurable (hn.aestronglyMeasurable.mul hφ)))
    (by filter_upwards [hmA,ha0] with w hw hz; rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hz (sq_nonneg _))]; exact hw)
  let g:=fun w=>2*((dx w)^2+(dy w)^2)+2*B^2*s^2*(a w*(φ w)^2)
  have hg:IntegrableOn g annulus volume:=((hDx.add hDy).const_mul 2).add (hA.const_mul _)
  have hb:∀ᵐ w∂annulusMeasure,(nx w*φ w+n w*dx w)^2+(ny w*φ w+n w*dy w)^2≤g w:=by
    filter_upwards [hn1,hnD] with w hnw hdw
    have hn2:(n w)^2≤1:=by rw [←sq_abs (n w)]; nlinarith [mul_le_mul hnw hnw (abs_nonneg (n w)) zero_le_one]
    have hdx2:=mul_le_mul_of_nonneg_right hn2 (sq_nonneg (dx w))
    have hdy2:=mul_le_mul_of_nonneg_right hn2 (sq_nonneg (dy w))
    have hd:=mul_le_mul_of_nonneg_right hdw (sq_nonneg (φ w))
    dsimp [g]
    nlinarith only [sq_nonneg (nx w*φ w-n w*dx w),sq_nonneg (ny w*φ w-n w*dy w),hdx2,hdy2,hd]
  have hf:AEStronglyMeasurable (fun w=>(nx w*φ w+n w*dx w)^2+(ny w*φ w+n w*dy w)^2) annulusMeasure:=
    ((continuous_id.pow 2).comp_aestronglyMeasurable ((hnx.aestronglyMeasurable.mul hφ).add (hn.aestronglyMeasurable.mul hdx))).add
    ((continuous_id.pow 2).comp_aestronglyMeasurable ((hny.aestronglyMeasurable.mul hφ).add (hn.aestronglyMeasurable.mul hdy)))
  have hI:IntegrableOn (fun w=>(nx w*φ w+n w*dx w)^2+(ny w*φ w+n w*dy w)^2) annulus volume:=hg.mono' hf
    (hb.mono (fun w hw=>by rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hw))
  refine ⟨hmI,hI,?_⟩
  have hm:=mul_le_mul_of_nonneg_left (integral_mono_ae hmI hA hmA) (sq_nonneg s)
  have he:∫ w,g w ∂annulusMeasure=2*((∫ w in annulus,(dx w)^2)+(∫ w in annulus,(dy w)^2))+
      2*B^2*s^2*(∫ w in annulus,a w*(φ w)^2):=by
    unfold g
    rw [integral_add (show Integrable (fun w=>2*(dx w^2+dy w^2)) annulusMeasure from (hDx.add hDy).const_mul 2) (show Integrable (fun w=>2*B^2*s^2*(a w*φ w^2)) annulusMeasure from hA.const_mul _),integral_const_mul,integral_add hDx hDy,integral_const_mul]
  have hh:=(integral_mono_ae hI hg hb).trans_eq he
  unfold weightedNormalTestMass weightedNormalTestGradient
  nlinarith only [hm,hh]

theorem normalTestActualProductDerivative (g h:ℝ→ℝ) (g' h' x:ℝ)
    (hg:HasDerivAt g g' x) (hh:HasDerivAt h h' x) :
    HasDerivAt (fun t=>g t*h t) (g'*h x+g x*h') x := hg.mul hh

#print axioms normalTestEnergyBound
#print axioms normalTestActualProductDerivative
end
end LuRowlettLogPotential
