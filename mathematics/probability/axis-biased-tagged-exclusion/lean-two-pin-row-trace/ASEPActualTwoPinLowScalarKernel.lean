import ASEPActualOneAxisLogStrip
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

def stripLogBand (n:ℕ) (δ:ℝ) (x:UnitAddCircle):ℝ≥0∞:=
  ({x|oneAxisRadius x≤δ}:Set UnitAddCircle).indicator (fun x=>ENNReal.ofReal (stripLog n x)) x
theorem stripLogBand_measurable (n:ℕ) (δ:ℝ):Measurable (stripLogBand n δ):=
  (stripLog_measurable n).ennreal_ofReal.indicator (measurableSet_le oneAxisRadius_continuous.measurable measurable_const)
theorem oneAxisRadius_ae_pos:∀ᵐ x:UnitAddCircle ∂volume,0<oneAxisRadius x:=by
  apply ae_iff.mpr
  have h:=oneAxisBandVolume_le 0 le_rfl (by norm_num)
  rw [ENNReal.ofReal_zero] at h
  exact le_antisymm ((measure_mono (show {x:UnitAddCircle|¬0<oneAxisRadius x}⊆{x|oneAxisRadius x≤0} from fun x hx=>le_of_not_gt hx)).trans h) (zero_le _)
theorem scalarTorusSymbol_ae_pos:∀ᵐ x:UnitTorus2 ∂volume,0<scalarTorusSymbol x:=by
  apply ae_iff.mpr
  have h:=actualSymbol_sublevel_volume 0 le_rfl (by norm_num)
  norm_num at h
  exact le_antisymm ((measure_mono (show {x:UnitTorus2|¬0<scalarTorusSymbol x}⊆{x|scalarTorusSymbol x≤0} from fun x hx=>le_of_not_gt hx)).trans h.le) (zero_le _)

def twoPinScalarKernel (n:ℕ) (p:UnitTorus2) (lam δ:ℝ) (q r:UnitTorus2):ℝ≥0∞:=
  if physicalMomentumRadius (p+q+r)≤δ then ENNReal.ofReal (referenceFiberLog n (p+q+r)/(lam+scalarTorusSymbol q+scalarTorusSymbol r)) else 0

theorem referenceFiberLog_measurable (n:ℕ):Measurable (referenceFiberLog n):=by
  change Measurable (fun z:UnitTorus2=>Real.log (2+(n:ℝ)/physicalMomentumRadius z))
  exact (measurable_const.add (measurable_const.div physicalMomentumRadius_continuous.measurable)).log

theorem twoPinKernel_measurable (n:ℕ) (p:UnitTorus2) (lam δ:ℝ):
    Measurable (Function.uncurry (twoPinScalarKernel n p lam δ)):=by
  unfold Function.uncurry twoPinScalarKernel
  have h:Measurable (fun w:UnitTorus2×UnitTorus2=>p+w.1+w.2):=(measurable_const.add measurable_fst).add measurable_snd
  exact Measurable.ite (measurableSet_le (physicalMomentumRadius_continuous.measurable.comp h) measurable_const)
    (((referenceFiberLog_measurable n).comp h).div ((measurable_const.add (scalarTorusSymbol_continuous.measurable.comp measurable_fst)).add
      (scalarTorusSymbol_continuous.measurable.comp measurable_snd))).ennreal_ofReal measurable_const

theorem oneAxisEnergy_pair_le (r:UnitTorus2):oneAxisEnergy (r 1)≤scalarTorusSymbol r:=by
  unfold oneAxisEnergy
  rw [freeAxisPrincipal,actualSymbol_principal]
  exact le_add_of_nonneg_left (by nlinarith [Real.cos_le_one (actualPrincipalCoord (r 0))])

theorem radius_axis_le (r:UnitTorus2):oneAxisRadius (r 0)≤physicalMomentumRadius r:=by
  unfold oneAxisRadius physicalMomentumRadius
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (actualPrincipalCoord (r 1))]

theorem twoPinKernel_point (n:ℕ) (p q:UnitTorus2) (lam δ:ℝ) (hlam:0≤lam) (hq:0<scalarTorusSymbol q)
    (x y:UnitAddCircle) (hx:0<oneAxisRadius (p 0+q 0+x)):
    twoPinScalarKernel n p lam δ q (torusPair.symm (x,y))≤
      stripLogBand n δ (p 0+q 0+x)*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
  let r:=torusPair.symm (x,y)
  have hr0:r 0=x:=rfl
  have hr1:r 1=y:=rfl
  have hR:oneAxisRadius (p 0+q 0+x)≤physicalMomentumRadius (p+q+r):=by
    have h:=radius_axis_le (p+q+r)
    change oneAxisRadius (p 0+q 0+r 0)≤_ at h
    simpa only [hr0] using h
  unfold twoPinScalarKernel
  change (if physicalMomentumRadius (p+q+r)≤δ then _ else _)≤_
  split_ifs with hδ
  · have hband: p 0+q 0+x∈{x:UnitAddCircle|oneAxisRadius x≤δ}:=hR.trans hδ
    unfold stripLogBand
    rw [Set.indicator_of_mem hband,←ENNReal.ofReal_mul (stripLog_nonneg n _)]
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
  · exact zero_le _

theorem actualTwoPinLowScalarKernel (n:ℕ) (p:UnitTorus2) (lam δ:ℝ) (hlam:0≤lam) (hδ:0<δ) (hδ1:δ≤1):
    (∫⁻ q:UnitTorus2,∫⁻ r:UnitTorus2,twoPinScalarKernel n p lam δ q r)≤ENNReal.ofReal (15*δ*Real.log (2+(n:ℝ)/δ)):=by
  let B:=ENNReal.ofReal (5*δ*Real.log (2+(n:ℝ)/δ))
  let H:=fun q:UnitTorus2=>∫⁻ y:UnitAddCircle,ENNReal.ofReal (threeMomentumGreen (q,y))
  have hpt:∀ᵐ q:UnitTorus2 ∂volume,(∫⁻ r:UnitTorus2,twoPinScalarKernel n p lam δ q r)≤B*H q:=by
    filter_upwards [scalarTorusSymbol_ae_pos] with q hq
    let F:=fun w:UnitAddCircle×UnitAddCircle=>twoPinScalarKernel n p lam δ q (torusPair.symm w)
    have hpm:Measurable (fun w:UnitAddCircle×UnitAddCircle=>(q,torusPair.symm w)):=
      (measurable_const:Measurable (fun _:UnitAddCircle×UnitAddCircle=>q)).prodMk torusPair.symm.measurable
    have hm:Measurable F:=by
      change Measurable (Function.uncurry (twoPinScalarKernel n p lam δ) ∘ (fun w:UnitAddCircle×UnitAddCircle=>(q,torusPair.symm w)))
      exact (twoPinKernel_measurable n p lam δ).comp hpm
    have hmp:MeasurePreserving torusPair.symm ((volume:Measure UnitAddCircle).prod volume) (volume:Measure UnitTorus2):=
      MeasurePreserving.symm torusPair torusPair_measurePreserving
    rw [←hmp.lintegral_comp_emb torusPair.symm.measurableEmbedding,lintegral_prod F hm.aemeasurable]
    rw [lintegral_lintegral_swap (f:=fun x y=>F (x,y)) hm.aemeasurable]
    unfold H
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono;intro y
    have hS:= (measurePreserving_add_left (volume:Measure UnitAddCircle) (p 0+q 0)).quasiMeasurePreserving.ae oneAxisRadius_ae_pos
    calc
      _≤∫⁻ x:UnitAddCircle,stripLogBand n δ (p 0+q 0+x)*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
        apply lintegral_mono_ae
        filter_upwards [hS] with x hx
        exact twoPinKernel_point n p q lam δ hlam hq x y hx
      _=(∫⁻ x:UnitAddCircle,stripLogBand n δ x)*ENNReal.ofReal (threeMomentumGreen (q,y)):=by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,(measurePreserving_add_left (volume:Measure UnitAddCircle) (p 0+q 0)).lintegral_comp (stripLogBand_measurable n δ)]
      _≤_:=by
        apply mul_le_mul_right'
        unfold stripLogBand
        rw [lintegral_indicator (measurableSet_le oneAxisRadius_continuous.measurable measurable_const)]
        exact stripLogIntegral n δ hδ hδ1
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold H
  have hm:Measurable (fun w:UnitTorus2×UnitAddCircle=>ENNReal.ofReal (threeMomentumGreen w)):=
    (((scalarTorusSymbol_continuous.measurable.comp measurable_fst).add (oneAxisEnergy_continuous.measurable.comp measurable_snd)).inv).ennreal_ofReal
  rw [←lintegral_prod _ hm.aemeasurable]
  apply le_trans (mul_le_mul_left' threeMomentumGreenIntegral B)
  unfold B
  rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by
    have h:0≤Real.log (2+(n:ℝ)/δ):=by
      apply Real.log_nonneg
      have hh:0≤(n:ℝ)/δ:=by positivity
      linarith
    positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf;exact le_rfl

#print axioms actualTwoPinLowScalarKernel
end
end ASEPTwoPin
