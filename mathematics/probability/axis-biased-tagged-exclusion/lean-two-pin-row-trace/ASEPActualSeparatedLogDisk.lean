import ASEPActualMomentumRadiusTriangle
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem physicalRadius_closedBall (z:UnitTorus2) (δ:ℝ) (h:physicalMomentumRadius z≤δ):z∈actualMomentumBall δ:=by
  let K:ℝ×ℝ:=(actualPrincipalCoord (z 0),actualPrincipalCoord (z 1))
  have h0:0≤physicalMomentumRadius z:=Real.sqrt_nonneg _
  have hδ:0≤δ:=h0.trans h
  have hsq:(physicalMomentumRadius z)^2=K.1^2+K.2^2:=Real.sq_sqrt (by positivity)
  have hK:K.1^2+K.2^2≤δ^2:=by rw [←hsq];nlinarith
  have hx:|K.1|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ).1;rw [sq_abs];nlinarith [sq_nonneg K.2]
  have hy:|K.2|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ).1;rw [sq_abs];nlinarith [sq_nonneg K.1]
  exact ⟨K,⟨⟨abs_le.mp hx,abs_le.mp hy⟩,hK⟩,actualPrincipalCoord_torus z⟩

theorem physicalRadiusClosedSublevel (a:ℝ) (ha:0<a) (ha1:a≤1):
    (volume:Measure UnitTorus2) {z|physicalMomentumRadius z≤a}≤ENNReal.ofReal (a^2):=by
  apply (measure_mono (show {z:UnitTorus2|physicalMomentumRadius z≤a}⊆actualMomentumBall a from fun z hz=>physicalRadius_closedBall z a hz)).trans
  apply (actualBall_area_bound a ha.le (by linarith [Real.two_le_pi])).trans
  rw [←ENNReal.ofReal_pow (by positivity) 2]
  apply ENNReal.ofReal_le_ofReal
  have h: a/Real.pi≤a:= (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  exact (sq_le_sq₀ (by positivity) ha.le).2 h

def shiftedRadiusDisk (p:UnitTorus2) (δ:ℝ):Set UnitTorus2:={q|physicalMomentumRadius (p+q)≤δ}
theorem shiftedRadiusDisk_measurable (p:UnitTorus2) (δ:ℝ):MeasurableSet (shiftedRadiusDisk p δ):=
  measurableSet_le (physicalMomentumRadius_continuous.measurable.comp (measurable_const.add measurable_id)) measurable_const

theorem shiftedRadiusDisk_volume (p:UnitTorus2) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    (volume:Measure UnitTorus2) (shiftedRadiusDisk p δ)≤ENNReal.ofReal (δ^2):=by
  have h:(volume:Measure UnitTorus2) (shiftedRadiusDisk p δ)=(volume:Measure UnitTorus2) {z|physicalMomentumRadius z≤δ}:=
    (measurePreserving_add_left volume p).measure_preimage (measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const).nullMeasurableSet
  rw [h];exact physicalRadiusClosedSublevel δ hδ hδ1

theorem shiftedLogDiskMass (n:ℕ) (p:UnitTorus2) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    (∫⁻ q:UnitTorus2 in shiftedRadiusDisk p δ,ENNReal.ofReal (referenceFiberLog n (p+q)))≤
      ENNReal.ofReal (5*δ^2*Real.log (2+(n:ℝ)/δ)):=by
  let L:=Real.log (2+(n:ℝ)/δ)
  have hL:1/2≤L:=by
    unfold L
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have h:0≤(n:ℝ)/δ:=by positivity
    linarith
  apply le_trans (lintegral_mono (fun q=>ENNReal.ofReal_le_ofReal (referenceLog_split n δ hδ (p+q))))
  change (∫⁻ q:UnitTorus2 in shiftedRadiusDisk p δ,ENNReal.ofReal (L+logNearRadius δ (p+q)))≤_
  simp_rw [ENNReal.ofReal_add (by linarith [hL]:0≤L) (logNearRadius_nonneg δ hδ _)]
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
  apply le_trans (add_le_add (mul_le_mul_left' (shiftedRadiusDisk_volume p δ hδ hδ1) _)
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (logNearRadius_integral δ hδ hδ1 p)))
  rw [←ENNReal.ofReal_mul (by linarith [hL]),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold L at *
  have h:0≤δ^2:=sq_nonneg _
  nlinarith [mul_nonneg h (show 0≤2*Real.log (2+(n:ℝ)/δ)-1 by linarith)]

theorem separatedRadiusLower (p q:UnitTorus2) (δ:ℝ) (hp:2*δ≤physicalMomentumRadius p)
    (hq:q∈shiftedRadiusDisk p δ):
    physicalMomentumRadius p/2≤physicalMomentumRadius q:=by
  have h:=physicalMomentumRadius_add (p+q) (-q)
  rw [add_neg_cancel_right,physicalMomentumRadius_neg] at h
  have hh:physicalMomentumRadius (p+q)≤δ:=hq
  linarith

theorem actualSeparatedSymbolLower (p q:UnitTorus2) (δ:ℝ) (hδ:0<δ) (hp:2*δ≤physicalMomentumRadius p)
    (hq:q∈shiftedRadiusDisk p δ):
    (physicalMomentumRadius p)^2/16≤scalarTorusSymbol q:=by
  have hq':=separatedRadiusLower p q δ hp hq
  have hbase:=actualSymbol_principal_coercive q
  rw [←show (physicalMomentumRadius q)^2=(actualPrincipalCoord (q 0))^2+(actualPrincipalCoord (q 1))^2 from Real.sq_sqrt (by positivity)] at hbase
  have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hq0:0≤physicalMomentumRadius q:=Real.sqrt_nonneg _
  have hp0:0≤physicalMomentumRadius p:=Real.sqrt_nonneg _
  have hr:(physicalMomentumRadius p)^2≤4*(physicalMomentumRadius q)^2:=by nlinarith
  have hh:(physicalMomentumRadius q)^2/4≤4/Real.pi^2*(physicalMomentumRadius q)^2:=by
    have hp2:0<Real.pi^2:=by positivity
    calc
      _ ≤ (4*(physicalMomentumRadius q)^2)/Real.pi^2:=(le_div_iff₀ hp2).2 (by nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (physicalMomentumRadius q))])
      _ = _:=by ring
  linarith

theorem actualSeparatedLogDiskIntegral (n:ℕ) (p:UnitTorus2) (δ lam:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (hlam:0≤lam) (hp:2*δ≤physicalMomentumRadius p):
    (∫⁻ q:UnitTorus2 in shiftedRadiusDisk p δ,
      ENNReal.ofReal (referenceFiberLog n (p+q)/(lam+scalarTorusSymbol q)))≤
      ENNReal.ofReal (80*δ^2*Real.log (2+(n:ℝ)/δ)/(physicalMomentumRadius p)^2):=by
  let R:=physicalMomentumRadius p
  have hR:0<R:=by unfold R;linarith
  have hw:0≤16/R^2:=by positivity
  have hL:0≤Real.log (2+(n:ℝ)/δ):=by
    apply Real.log_nonneg
    have h:0≤(n:ℝ)/δ:=by positivity
    linarith
  have hpoint:∀ᵐ q:UnitTorus2 ∂(volume.restrict (shiftedRadiusDisk p δ)),
      ENNReal.ofReal (referenceFiberLog n (p+q)/(lam+scalarTorusSymbol q))≤
        ENNReal.ofReal (16/R^2)*ENNReal.ofReal (referenceFiberLog n (p+q)):=by
    filter_upwards [ae_restrict_mem (shiftedRadiusDisk_measurable p δ)] with q hq
    have hg: R^2/16≤lam+scalarTorusSymbol q:=by
      have h:=actualSeparatedSymbolLower p q δ hδ hp hq
      unfold R
      linarith
    have hh:0<lam+scalarTorusSymbol q:=lt_of_lt_of_le (by positivity:0<R^2/16) hg
    have hi:(lam+scalarTorusSymbol q)⁻¹≤16/R^2:=by
      have h: (lam+scalarTorusSymbol q)⁻¹≤(R^2/16)⁻¹:=(inv_le_inv₀ hh (by positivity)).2 hg
      simpa [inv_div] using h
    rw [←ENNReal.ofReal_mul hw,div_eq_mul_inv,mul_comm _ ((lam+scalarTorusSymbol q)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hi (referenceFiberLog_pos n _).le
  apply le_trans (lintegral_mono_ae hpoint)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans (mul_le_mul_left' (shiftedLogDiskMass n p δ hδ hδ1) _)
  rw [←ENNReal.ofReal_mul hw]
  apply ENNReal.ofReal_le_ofReal
  unfold R
  ring_nf
  exact le_rfl

#print axioms shiftedLogDiskMass
#print axioms actualSeparatedLogDiskIntegral

end
end ASEPTwoPin
