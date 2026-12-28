import ASEPActualDegreeOneDriftSlice
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualPrincipalBandMeasure (r:ℝ) (hr:0≤r) (hrπ:r<Real.pi):
    (volume:Measure UnitAddCircle) {z | |actualPrincipalCoord z|≤r}≤ENNReal.ofReal (r/Real.pi):=by
  let I:=unitToMomentum ⁻¹' momentumBand r
  have hsub:{z:UnitAddCircle | |actualPrincipalCoord z|≤r}⊆I:=by
    intro z hz
    exact ⟨actualPrincipalCoord z,abs_le.mp hz,actualPrincipalCoord_rep z⟩
  apply (measure_mono hsub).trans_eq
  have hv:=actualUnitScaleMPUnit.measure_preimage (momentumBand_measurable r).nullMeasurableSet
  change (volume:Measure UnitAddCircle) I=AddCircle.haarAddCircle (momentumBand r) at hv
  rw [hv,←momentumBand_haar r hr hrπ]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

def actualDriftRectangle (A B δ r:ℝ):Set (UnitAddCircle×UnitAddCircle):=
  {z | |actualPrincipalCoord z.1|≤r ∧ |actualPrincipalCoord z.2|≤r ∧
    |A*Real.sin (actualPrincipalCoord z.2)+B*Real.sin (actualPrincipalCoord z.1)|≤δ}

theorem actualDriftRectangle_measurable (A B δ r:ℝ):MeasurableSet (actualDriftRectangle A B δ r):=by
  unfold actualDriftRectangle
  exact (measurableSet_le (actualPrincipalAbs_continuous.comp continuous_fst).measurable measurable_const).inter
    ((measurableSet_le (actualPrincipalAbs_continuous.comp continuous_snd).measurable measurable_const).inter
      (measurableSet_le (((continuous_const.mul (principalSin_continuous.comp continuous_snd)).add
        (continuous_const.mul (principalSin_continuous.comp continuous_fst))).abs.measurable) measurable_const))

theorem actualDriftRectangle_measure (A B δ r:ℝ) (hA:A≠0) (hδ:0≤δ) (hr:0≤r) (hr1:r≤1):
    ((volume:Measure UnitAddCircle).prod volume) (actualDriftRectangle A B δ r)≤
      ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*δ/|A|):=by
  let I:Set UnitAddCircle:={x | |actualPrincipalCoord x|≤r}
  have hI:MeasurableSet I:=measurableSet_le actualPrincipalAbs_continuous.measurable measurable_const
  let C:=ENNReal.ofReal (2*δ/|A|)
  rw [Measure.prod_apply (actualDriftRectangle_measurable A B δ r)]
  calc
    _≤∫⁻ x:UnitAddCircle,I.indicator (fun _=>C) x:=by
      apply lintegral_mono;intro x
      by_cases hx:x∈I
      · rw [Set.indicator_of_mem hx]
        change (volume:Measure UnitAddCircle) (Prod.mk x ⁻¹' actualDriftRectangle A B δ r)≤C
        apply (measure_mono (show Prod.mk x ⁻¹' actualDriftRectangle A B δ r⊆
          {z | |actualPrincipalCoord z|≤r ∧ |A*Real.sin (actualPrincipalCoord z)+B*Real.sin (actualPrincipalCoord x)|≤δ}
          from fun y hy=>hy.2)).trans
        exact actualDegreeOneDriftSlice A (B*Real.sin (actualPrincipalCoord x)) δ r hA hδ hr1
      · rw [Set.indicator_of_notMem hx]
        have he:Prod.mk x ⁻¹' actualDriftRectangle A B δ r=∅:=by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy;exact hx hy.1
        change (volume:Measure UnitAddCircle) (Prod.mk x ⁻¹' actualDriftRectangle A B δ r)≤0
        rw [he,measure_empty]
    _=C*(volume:Measure UnitAddCircle) I:=by rw [lintegral_indicator hI,lintegral_const,Measure.restrict_apply_univ]
    _≤_:=by rw [mul_comm];exact mul_le_mul_right' (actualPrincipalBandMeasure r hr (by linarith [Real.two_le_pi])) _

theorem actualDegreeOneDriftRadiusStripArea (ρ:ℝ) (v:Fin 2→ℝ) (hA:ρ*v 1≠0)
    (δ r:ℝ) (hδ:0≤δ) (hr:0≤r) (hr1:r≤1):
    (volume:Measure UnitTorus2) {z | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤δ}≤
      ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*δ/|ρ*v 1|):=by
  let S:=actualDriftRectangle (ρ*v 1) (ρ*v 0) δ r
  have hsub:{z:UnitTorus2 | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤δ}⊆torusPair ⁻¹' S:=by
    intro z hz
    have h0:|actualPrincipalCoord (z 0)|≤physicalMomentumRadius z:=by
      unfold physicalMomentumRadius
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1:|actualPrincipalCoord (z 1)|≤physicalMomentumRadius z:=by
      unfold physicalMomentumRadius
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    change |actualPrincipalCoord (z 0)|≤r ∧ |actualPrincipalCoord (z 1)|≤r ∧
      |(ρ*v 1)*Real.sin (actualPrincipalCoord (z 1))+(ρ*v 0)*Real.sin (actualPrincipalCoord (z 0))|≤δ
    refine ⟨h0.trans hz.1,h1.trans hz.1,?_⟩
    convert hz.2 using 2
    unfold actualReferenceFiberDrift;rw [Fin.sum_univ_two];ring
  apply (measure_mono hsub).trans
  rw [torusPair_measurePreserving.measure_preimage (actualDriftRectangle_measurable _ _ _ _).nullMeasurableSet]
  exact actualDriftRectangle_measure _ _ δ r hA hδ hr hr1

#print axioms actualDriftRectangle_measure
#print axioms actualDegreeOneDriftRadiusStripArea
end
end ASEPTwoPin
