import ASEPFiniteRangeMarkedWeightedCorrectedDensityEnlarge
import ASEPFiniteRangeMarkedWeightedCorrectedBracketPath
import ASEPActualPalmMarkedCorrectedBracketUniformDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedWeightedCorrectedBracketUniformDifference (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0)
    (e:ℝ) (he:0<e):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀T t:NNReal,t≤T→
      |asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h t a|≤
      e*(asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g T a+asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h T a)+
        e⁻¹*asepFiniteRangeMarkedCylinderBracket D ρ p (V∪W) (fun B=>g B-h B) T a:=by
  let d:=fun B:Finset Site=>g B-h B
  have hd:=actualPalmCylinderUnionSubSupport V W g h hg hh
  have hRd:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V∪W) d η).im=0:=by
    intro η
    change (actualCylinderEval ρ _ (V∪W) (fun B=>g B-h B) η).im=0
    rw [congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) η,Pi.sub_apply,Complex.sub_im,hRg,hRh,sub_self]
  let G:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  let H:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k W h
  let J:=asepFiniteRangeMarkedCylinderBracketObs D ρ p (V∪W) d
  filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hRg,
    asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k W h hh hRh,
    asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos (V∪W) d,
    asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k V g hg hRg,
    asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k W h hh hRh,
    asepFiniteRangeMarkedCylinderBracketContinuousMonotone D ρ hρ hρ1 p hp hpos (V∪W) d hd hRd] with a ha hb hc hma hmb hmc
  intro T t ht
  have hPoint: |asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h t a|≤
      e*(asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a+asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h t a)+
        e⁻¹*asepFiniteRangeMarkedCylinderBracket D ρ p (V∪W) d t a:=by
    rw [ha t,hb t,hc t]
    let z:=fun (v:ℝ)=>asepFiniteRangeMarkedJointRegularization D a v.toNNReal
    let f:=fun v:ℝ=>(G.1 (z v)).re
    let b:=fun v:ℝ=>(H.1 (z v)).re
    let c:=fun v:ℝ=>(J.1 (z v)).re
    have hI (Q:(asepFiniteRangeMarkedSupClosure D)):IntervalIntegrable (fun v:ℝ=>(Q.1 (z v)).re) volume 0 (t:ℝ):=by
      change IntervalIntegrable (fun v:ℝ=>(Q.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) volume 0 (t:ℝ)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(t:ℝ) from t.2)]
      have hm:Measurable (fun v:ℝ=>(Q.1 (z v)).re):=by
        simpa only [zero_add] using (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D 0 Q).comp (measurable_const.prodMk measurable_id)
      exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖Q‖
        (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) Q.1 _))
    have hf:IntervalIntegrable f volume 0 (t:ℝ):=hI G
    have hb':IntervalIntegrable b volume 0 (t:ℝ):=hI H
    have hc':IntervalIntegrable c volume 0 (t:ℝ):=hI J
    unfold asepFiniteRangeMarkedSupIntegrated
    simp only [zero_add]
    change |(∫v in 0..(t:ℝ),f v)-(∫v in 0..(t:ℝ),b v)|≤e*((∫v in 0..(t:ℝ),f v)+(∫v in 0..(t:ℝ),b v))+e⁻¹*(∫v in 0..(t:ℝ),c v)
    rw [←intervalIntegral.integral_sub hf hb',←intervalIntegral.integral_add hf hb',←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add ((hf.add hb').const_mul e) (hc'.const_mul e⁻¹)]
    apply le_trans (intervalIntegral.abs_integral_le_integral_abs t.2)
    apply intervalIntegral.integral_mono_on t.2 (hf.sub hb').abs (((hf.add hb').const_mul e).add (hc'.const_mul e⁻¹))
    intro v hv
    unfold f b c G H J
    rw [asepFiniteRangeMarkedWeightedCorrectedBracketObsEval D ρ hρ hρ1 p k V g hg hRg,asepFiniteRangeMarkedWeightedCorrectedBracketObsEval D ρ hρ hρ1 p k W h hh hRh,
      asepFiniteRangeMarkedCylinderBracketObsEval D ρ hρ hρ1 p (V∪W) d hd hRd]
    exact asepFiniteRangeMarkedWeightedCorrectedDensityDifference D ρ hρ hρ1 p hp k V W g h hg hh hRg hRh (z v).1 e he
  exact hPoint.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hma.2.2 ht) (hmb.2.2 ht)) he.le) (mul_le_mul_of_nonneg_left (hmc.2.2 ht) (inv_nonneg.mpr he.le)))

#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketUniformDifference
end
end ASEPTwoPin
