import ASEPActualPhysicalHighProjectionLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem physicalRadiusSublevel (a:ℝ) (ha:0<a) (ha1:a≤1):
    (volume:Measure UnitTorus2) {z|physicalMomentumRadius z<a}≤ENNReal.ofReal (a^2):=by
  apply (measure_mono (show {z:UnitTorus2|physicalMomentumRadius z<a}⊆actualMomentumBall a from fun z hz=>physicalRadius_ball z a hz)).trans
  apply (actualBall_area_bound a ha.le (by linarith [Real.two_le_pi])).trans
  rw [←ENNReal.ofReal_pow (by positivity) 2]
  apply ENNReal.ofReal_le_ofReal
  have h: a/Real.pi≤a:= (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  exact (sq_le_sq₀ (by positivity) ha.le).2 h

def logNearRadius (a:ℝ) (z:UnitTorus2):ℝ:=
  if 0<physicalMomentumRadius z∧physicalMomentumRadius z<a then Real.log (a/physicalMomentumRadius z) else 0

theorem logNearRadius_measurable (a:ℝ):Measurable (logNearRadius a):=by
  unfold logNearRadius
  exact Measurable.ite ((measurableSet_lt measurable_const physicalMomentumRadius_continuous.measurable).inter
    (measurableSet_lt physicalMomentumRadius_continuous.measurable measurable_const))
    (measurable_const.div physicalMomentumRadius_continuous.measurable).log measurable_const

theorem logNearRadius_nonneg (a:ℝ) (ha:0<a) (z:UnitTorus2):0≤logNearRadius a z:=by
  unfold logNearRadius
  split_ifs with hz
  · exact Real.log_nonneg ((le_div_iff₀ hz.1).2 (by linarith [hz.2]))
  · exact le_rfl

theorem logNearRadius_tail (a:ℝ) (ha:0<a) (ha1:a≤1) (t:ℝ) (ht:0<t):
    (volume:Measure UnitTorus2) {z|t<logNearRadius a z}≤ENNReal.ofReal (a^2*Real.exp (-t)):=by
  have hR:a/Real.exp t≤1:=(div_le_iff₀ (Real.exp_pos t)).2 (by simpa using ha1.trans (Real.one_le_exp ht.le))
  have h1:a/Real.exp t>0:=by positivity
  have hs:{z:UnitTorus2|t<logNearRadius a z}⊆{z:UnitTorus2|physicalMomentumRadius z<a/Real.exp t}:=by
    intro z hz
    unfold logNearRadius at hz
    change t<(if 0<physicalMomentumRadius z∧physicalMomentumRadius z<a then _ else _) at hz
    split_ifs at hz with hp
    · have h:Real.exp t<a/physicalMomentumRadius z:=(Real.lt_log_iff_exp_lt (div_pos ha hp.1)).mp hz
      exact (lt_div_iff₀ (Real.exp_pos t)).2 (by nlinarith [(lt_div_iff₀ hp.1).mp h])
    · linarith
  apply (measure_mono hs).trans
  apply (physicalRadiusSublevel (a/Real.exp t) h1 hR).trans
  rw [Real.exp_neg]
  apply ENNReal.ofReal_le_ofReal
  have he:1≤Real.exp t:=Real.one_le_exp ht.le
  have he0:0<Real.exp t:=Real.exp_pos _
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos he0)).2
  rw [show a^2*(Real.exp t)⁻¹*(Real.exp t)^2=a^2*Real.exp t by field_simp]
  nlinarith [sq_nonneg a]

theorem expNegativeHalfIntegral:
    (∫⁻ t:ℝ in Ioi 0,ENNReal.ofReal (Real.exp (-t)))≤2:=by
  let s:=fun k:ℕ=>Icc (k:ℝ) ((k:ℝ)+1)
  have hs:Ioi (0:ℝ)⊆⋃ k:ℕ,s k:=by
    intro t ht;refine Set.mem_iUnion.mpr ⟨⌊t⌋₊,?_⟩
    exact ⟨Nat.floor_le (le_of_lt ht),(Nat.lt_floor_add_one t).le⟩
  apply (lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl).trans
  apply (lintegral_iUnion_le s _).trans
  have h (k:ℕ):(∫⁻ t:ℝ in s k,ENNReal.ofReal (Real.exp (-t)))≤(2⁻¹:ℝ≥0∞)^k:=by
    have h2:(2:ℝ)≤Real.exp 1:=by linarith [Real.add_one_le_exp 1]
    have hp:(Real.exp 1)⁻¹≤(2:ℝ)⁻¹:=(inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 h2
    have he:ENNReal.ofReal (Real.exp (-(k:ℝ)))≤(2⁻¹:ℝ≥0∞)^k:=by
      rw [Real.exp_neg,show Real.exp (k:ℝ)=Real.exp 1^k by rw [←Real.exp_nat_mul,mul_one],←inv_pow,ENNReal.ofReal_pow (by positivity)]
      apply pow_le_pow_left' _ _
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ))]
      exact ENNReal.ofReal_le_ofReal hp
    have hm: (volume:Measure ℝ) (s k)=1:=by unfold s;rw [Real.volume_Icc];ring_nf;norm_num
    calc
      _ ≤ ∫⁻ (_:ℝ) in s k,(2⁻¹:ℝ≥0∞)^k:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp).2 (neg_le_neg ht.1))).trans he
      _=_:=by rw [lintegral_const,Measure.restrict_apply_univ,hm,mul_one]
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_geometric]
  norm_num

theorem logNearRadius_integral (a:ℝ) (ha:0<a) (ha1:a≤1) (p:UnitTorus2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (logNearRadius a (p+z)))≤2*ENNReal.ofReal (a^2):=by
  rw [lintegral_eq_lintegral_meas_lt (f:=fun z:UnitTorus2=>logNearRadius a (p+z)) volume (Eventually.of_forall (fun _=>logNearRadius_nonneg a ha _))
    ((logNearRadius_measurable a).comp (measurable_const.add measurable_id)).aemeasurable]
  have h:(∫⁻ t:ℝ in Ioi 0,(volume:Measure UnitTorus2) {z|t<logNearRadius a (p+z)})≤
      ∫⁻ t:ℝ in Ioi 0,ENNReal.ofReal (a^2*Real.exp (-t)):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he:(volume:Measure UnitTorus2) {z|t<logNearRadius a (p+z)}=(volume:Measure UnitTorus2) {z|t<logNearRadius a z}:=
      (measurePreserving_add_left volume p).measure_preimage (measurableSet_lt measurable_const (logNearRadius_measurable a)).nullMeasurableSet
    rw [he];exact logNearRadius_tail a ha ha1 t ht
  apply h.trans
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_right' expNegativeHalfIntegral _

#print axioms logNearRadius_integral
end
end ASEPTwoPin
