import ASEPActualTwoPinWeightedIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
set_option maxHeartbeats 1500000
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem stripLogUnrestrictedIntegral (n:ℕ):
    (∫⁻ x:UnitAddCircle,ENNReal.ofReal (stripLog n x))≤ENNReal.ofReal (5*Real.log (2+(n:ℝ))):=by
  let L:=Real.log (2+(n:ℝ))
  have hL:1/2≤L:=by
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    linarith [show 0≤(n:ℝ) by positivity]
  calc
    _≤∫⁻ x:UnitAddCircle,ENNReal.ofReal (L+oneAxisNearLog 1 x):=lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (by simpa only [div_one] using stripLog_le n 1 (by norm_num) x)
    _=(∫⁻ _x:UnitAddCircle,ENNReal.ofReal L)+(∫⁻ x:UnitAddCircle,ENNReal.ofReal (oneAxisNearLog 1 x)):=by
      simp_rw [ENNReal.ofReal_add (by linarith:0≤L) (oneAxisNearLog_nonneg 1 (by norm_num) _)]
      rw [lintegral_add_left measurable_const]
    _≤ENNReal.ofReal L+2:=by
      rw [lintegral_const,measure_univ,mul_one]
      have h:=oneAxisNearLogIntegral 1 (by norm_num) (by norm_num);norm_num at h
      exact add_le_add_left h _
    _≤_:=by
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_add (by linarith:0≤L) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      linarith

def twoPinUnrestrictedKernel (n:ℕ) (p:UnitTorus2) (lam:ℝ) (q r:UnitTorus2):ℝ≥0∞:=
  ENNReal.ofReal (referenceFiberLog n (p+q+r)/(lam+scalarTorusSymbol q+scalarTorusSymbol r))

theorem twoPinUnrestrictedKernel_measurable (n:ℕ) (p:UnitTorus2) (lam:ℝ):
    Measurable (Function.uncurry (twoPinUnrestrictedKernel n p lam)):=by
  unfold Function.uncurry twoPinUnrestrictedKernel
  have h:Measurable (fun w:UnitTorus2×UnitTorus2=>p+w.1+w.2):=(measurable_const.add measurable_fst).add measurable_snd
  exact (((referenceFiberLog_measurable n).comp h).div ((measurable_const.add (scalarTorusSymbol_continuous.measurable.comp measurable_fst)).add
      (scalarTorusSymbol_continuous.measurable.comp measurable_snd))).ennreal_ofReal

theorem twoPinUnrestrictedKernel_point (n:ℕ) (p q:UnitTorus2) (lam:ℝ) (hlam:0≤lam) (hq:0<scalarTorusSymbol q)
    (x y:UnitAddCircle) (hx:0<oneAxisRadius (p 0+q 0+x)):
    twoPinUnrestrictedKernel n p lam q (torusPair.symm (x,y))≤
      ENNReal.ofReal (stripLog n (p 0+q 0+x))*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
  let r:=torusPair.symm (x,y)
  have hr0:r 0=x:=rfl
  have hr1:r 1=y:=rfl
  have hR:oneAxisRadius (p 0+q 0+x)≤physicalMomentumRadius (p+q+r):=by
    have h:=radius_axis_le (p+q+r)
    change oneAxisRadius (p 0+q 0+r 0)≤_ at h
    simpa only [hr0] using h
  unfold twoPinUnrestrictedKernel
  rw [←ENNReal.ofReal_mul (stripLog_nonneg n _)]
  apply ENNReal.ofReal_le_ofReal
  have hlog:referenceFiberLog n (p+q+r)≤stripLog n (p 0+q 0+x):=by
    change Real.log (2+(n:ℝ)/physicalMomentumRadius (p+q+r))≤Real.log (2+(n:ℝ)/oneAxisRadius (p 0+q 0+x))
    have hpos:0<physicalMomentumRadius (p+q+r):=hx.trans_le hR
    apply Real.log_le_log (by positivity)
    gcongr
  have hden:threeMomentumEnergy (q,y)≤lam+scalarTorusSymbol q+scalarTorusSymbol r:=by
    have h:=oneAxisEnergy_pair_le r
    rw [hr1] at h
    unfold threeMomentumEnergy;dsimp
    linarith
  have hE:0<threeMomentumEnergy (q,y):=add_pos_of_pos_of_nonneg hq (oneAxisEnergy_nonneg _)
  calc
    _≤stripLog n (p 0+q 0+x)/(threeMomentumEnergy (q,y)):=by
      apply div_le_div₀ (stripLog_nonneg n _) hlog hE hden
    _=_:=by unfold threeMomentumGreen;rw [div_eq_mul_inv]
theorem actualTwoPinUnrestrictedScalarKernel (n:ℕ) (p:UnitTorus2) (lam:ℝ) (hlam:0≤lam):
    (∫⁻ q:UnitTorus2,∫⁻ r:UnitTorus2,twoPinUnrestrictedKernel n p lam q r)≤ENNReal.ofReal (15*Real.log (2+(n:ℝ))):=by
  let B:=ENNReal.ofReal (5*Real.log (2+(n:ℝ)))
  let H:=fun q:UnitTorus2=>∫⁻ y:UnitAddCircle,ENNReal.ofReal (threeMomentumGreen (q,y))
  have hpt:∀ᵐ q:UnitTorus2 ∂volume,(∫⁻ r:UnitTorus2,twoPinUnrestrictedKernel n p lam q r)≤B*H q:=by
    filter_upwards [scalarTorusSymbol_ae_pos] with q hq
    let F:=fun w:UnitAddCircle×UnitAddCircle=>twoPinUnrestrictedKernel n p lam q (torusPair.symm w)
    have hpm:Measurable (fun w:UnitAddCircle×UnitAddCircle=>(q,torusPair.symm w)):=
      (measurable_const:Measurable (fun _:UnitAddCircle×UnitAddCircle=>q)).prodMk torusPair.symm.measurable
    have hm:Measurable F:=by
      change Measurable (Function.uncurry (twoPinUnrestrictedKernel n p lam) ∘ (fun w:UnitAddCircle×UnitAddCircle=>(q,torusPair.symm w)))
      exact (twoPinUnrestrictedKernel_measurable n p lam).comp hpm
    have hmp:MeasurePreserving torusPair.symm ((volume:Measure UnitAddCircle).prod volume) (volume:Measure UnitTorus2):=
      MeasurePreserving.symm torusPair torusPair_measurePreserving
    rw [←hmp.lintegral_comp_emb torusPair.symm.measurableEmbedding,lintegral_prod F hm.aemeasurable]
    rw [lintegral_lintegral_swap (f:=fun x y=>F (x,y)) hm.aemeasurable]
    unfold H
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono;intro y
    have hS:= (measurePreserving_add_left (volume:Measure UnitAddCircle) (p 0+q 0)).quasiMeasurePreserving.ae oneAxisRadius_ae_pos
    calc
      _≤∫⁻ x:UnitAddCircle,ENNReal.ofReal (stripLog n (p 0+q 0+x))*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
        apply lintegral_mono_ae
        filter_upwards [hS] with x hx
        exact twoPinUnrestrictedKernel_point n p q lam hlam hq x y hx
      _=(∫⁻ x:UnitAddCircle,ENNReal.ofReal (stripLog n x))*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,(measurePreserving_add_left (volume:Measure UnitAddCircle) (p 0+q 0)).lintegral_comp (stripLog_measurable n).ennreal_ofReal]
      _≤_:=by
        apply mul_le_mul_right'
        exact stripLogUnrestrictedIntegral n
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold H
  have hm:Measurable (fun w:UnitTorus2×UnitAddCircle=>ENNReal.ofReal (threeMomentumGreen w)):=
    (((scalarTorusSymbol_continuous.measurable.comp measurable_fst).add (oneAxisEnergy_continuous.measurable.comp measurable_snd)).inv).ennreal_ofReal
  rw [←lintegral_prod _ hm.aemeasurable]
  apply le_trans (mul_le_mul_left' threeMomentumGreenIntegral B)
  unfold B
  rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by
    have h:0≤Real.log (2+(n:ℝ)):=by
      apply Real.log_nonneg
      linarith [show 0≤(n:ℝ) by positivity]
    positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf;exact le_rfl

#print axioms actualTwoPinUnrestrictedScalarKernel
end
end ASEPTwoPin
