import ASEPActualThreeMomentumGreen
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def oneAxisRadius (x:UnitAddCircle):ℝ:=|actualPrincipalCoord x|
theorem oneAxisRadius_continuous:Continuous oneAxisRadius:=actualPrincipalAbs_continuous
theorem oneAxisBandVolume_le (a:ℝ) (ha0:0≤a) (ha:a≤1):
    (volume:Measure UnitAddCircle) {x|oneAxisRadius x≤a}≤ENNReal.ofReal a:=by
  have ha':a<Real.pi:=by linarith [Real.two_le_pi]
  have hs:{x:UnitAddCircle|oneAxisRadius x≤a}⊆unitToMomentum ⁻¹' momentumBand a:=by
    intro x hx
    exact ⟨actualPrincipalCoord x,abs_le.mp hx,actualPrincipalCoord_rep x⟩
  apply (measure_mono hs).trans
  rw [actualUnitScaleMPUnit.measure_preimage (momentumBand_measurable a).nullMeasurableSet]
  rw [←ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  change ENNReal.ofReal ((AddCircle.haarAddCircle:Measure MomentumCircle).real (momentumBand a))≤_
  rw [momentumBand_haar a ha0 ha']
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ Real.pi_pos).2
  nlinarith [Real.two_le_pi]

def oneAxisNearLog (a:ℝ) (x:UnitAddCircle):ℝ:=
  if 0<oneAxisRadius x∧oneAxisRadius x<a then Real.log (a/oneAxisRadius x) else 0
theorem oneAxisNearLog_measurable (a:ℝ):Measurable (oneAxisNearLog a):=by
  unfold oneAxisNearLog
  exact Measurable.ite ((measurableSet_lt measurable_const oneAxisRadius_continuous.measurable).inter
    (measurableSet_lt oneAxisRadius_continuous.measurable measurable_const)) (measurable_const.div oneAxisRadius_continuous.measurable).log measurable_const
theorem oneAxisNearLog_nonneg (a:ℝ) (ha:0<a) (x:UnitAddCircle):0≤oneAxisNearLog a x:=by
  unfold oneAxisNearLog
  split_ifs with hx
  · exact Real.log_nonneg ((le_div_iff₀ hx.1).2 (by linarith [hx.2]))
  · exact le_rfl
theorem oneAxisNearLog_tail (a:ℝ) (ha:0<a) (ha1:a≤1) (t:ℝ) (ht:0<t):
    (volume:Measure UnitAddCircle) {x|t<oneAxisNearLog a x}≤ENNReal.ofReal (a*Real.exp (-t)):=by
  have hR:a/Real.exp t≤1:=(div_le_iff₀ (Real.exp_pos t)).2 (by simpa using ha1.trans (Real.one_le_exp ht.le))
  have hs:{x:UnitAddCircle|t<oneAxisNearLog a x}⊆{x|oneAxisRadius x≤a/Real.exp t}:=by
    intro x hx
    unfold oneAxisNearLog at hx
    change t<(if 0<oneAxisRadius x∧oneAxisRadius x<a then _ else _) at hx
    split_ifs at hx with hp
    · have h:Real.exp t<a/oneAxisRadius x:=(Real.lt_log_iff_exp_lt (div_pos ha hp.1)).mp hx
      exact ((lt_div_iff₀ (Real.exp_pos t)).2 (by nlinarith [(lt_div_iff₀ hp.1).mp h])).le
    · linarith
  apply (measure_mono hs).trans
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact oneAxisBandVolume_le _ (by positivity) hR
theorem oneAxisNearLogIntegral (a:ℝ) (ha:0<a) (ha1:a≤1):
    (∫⁻ x:UnitAddCircle,ENNReal.ofReal (oneAxisNearLog a x))≤2*ENNReal.ofReal a:=by
  rw [lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall (oneAxisNearLog_nonneg a ha)) (oneAxisNearLog_measurable a).aemeasurable]
  have h:(∫⁻ t:ℝ in Ioi 0,(volume:Measure UnitAddCircle) {x|t<oneAxisNearLog a x})≤
      ∫⁻ t:ℝ in Ioi 0,ENNReal.ofReal (a*Real.exp (-t)):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact oneAxisNearLog_tail a ha ha1 t ht
  apply h.trans
  simp_rw [ENNReal.ofReal_mul ha.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_right' expNegativeHalfIntegral _

def stripLog (n:ℕ) (x:UnitAddCircle):ℝ:=Real.log (2+(n:ℝ)/oneAxisRadius x)
theorem stripLog_measurable (n:ℕ):Measurable (stripLog n):=
  (measurable_const.add (measurable_const.div oneAxisRadius_continuous.measurable)).log
theorem stripLog_nonneg (n:ℕ) (x:UnitAddCircle):0≤stripLog n x:=by
  unfold stripLog
  apply Real.log_nonneg
  have h:0≤(n:ℝ)/oneAxisRadius x:=by unfold oneAxisRadius;positivity
  linarith
theorem stripLog_le (n:ℕ) (δ:ℝ) (hδ:0<δ) (x:UnitAddCircle):
    stripLog n x≤Real.log (2+(n:ℝ)/δ)+oneAxisNearLog δ x:=by
  let r:=oneAxisRadius x
  have hr:0≤r:=abs_nonneg _
  have hnδ:0≤(n:ℝ)/δ:=by positivity
  change Real.log (2+(n:ℝ)/r)≤_
  unfold oneAxisNearLog
  change _≤Real.log (2+(n:ℝ)/δ)+(if 0<r∧r<δ then Real.log (δ/r) else 0)
  by_cases h:r=0
  · have h1:¬(0<r∧r<δ):=by simp [h]
    rw [if_neg h1,h];norm_num
    exact Real.log_le_log (by norm_num) (by linarith)
  · have hr':0<r:=lt_of_le_of_ne hr (Ne.symm h)
    by_cases hrA:r<δ
    · rw [if_pos ⟨hr',hrA⟩,←Real.log_mul (by linarith:2+(n:ℝ)/δ≠0) (ne_of_gt (div_pos hδ hr'))]
      apply Real.log_le_log (by positivity)
      have he:(2+(n:ℝ)/δ)*(δ/r)=2*(δ/r)+(n:ℝ)/r:=by field_simp
      have hle:1≤δ/r:=(le_div_iff₀ hr').2 (by simpa using hrA.le)
      linarith
    · rw [if_neg (fun h=>hrA h.2),add_zero]
      apply Real.log_le_log (by positivity)
      gcongr
      exact le_of_not_gt hrA

theorem stripLogIntegral (n:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    (∫⁻ x:UnitAddCircle in {x|oneAxisRadius x≤δ},ENNReal.ofReal (stripLog n x))≤
      ENNReal.ofReal (5*δ*Real.log (2+(n:ℝ)/δ)):=by
  let s:={x:UnitAddCircle|oneAxisRadius x≤δ}
  let L:=Real.log (2+(n:ℝ)/δ)
  have hL:1/2≤L:=by
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have hh:0≤(n:ℝ)/δ:=by positivity
    linarith
  calc
    _≤∫⁻ x:UnitAddCircle in s,ENNReal.ofReal (L+oneAxisNearLog δ x):=lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (stripLog_le n δ hδ x)
    _=(∫⁻ _x:UnitAddCircle in s,ENNReal.ofReal L)+(∫⁻ x:UnitAddCircle in s,ENNReal.ofReal (oneAxisNearLog δ x)):=by
      simp_rw [ENNReal.ofReal_add (by linarith:0≤L) (oneAxisNearLog_nonneg δ hδ _)]
      rw [lintegral_add_left measurable_const]
    _≤ENNReal.ofReal L*ENNReal.ofReal δ+2*ENNReal.ofReal δ:=by
      rw [lintegral_const,Measure.restrict_apply_univ]
      apply add_le_add (mul_le_mul_left' (oneAxisBandVolume_le δ hδ.le hδ1) _)
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (oneAxisNearLogIntegral δ hδ hδ1)
    _≤_:=by
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by linarith:0≤L),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change L*δ+2*δ≤5*δ*L
      nlinarith [mul_nonneg hδ.le (show 0≤L-1/2 by linarith)]

#print axioms oneAxisBandVolume_le
#print axioms stripLogIntegral
end
end ASEPTwoPin
