import ASEPActualDegreeOneDriftStripArea
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneDriftRadiusStripAreaFirst (ρ:ℝ) (v:Fin 2→ℝ) (hA:ρ*v 0≠0)
    (δ r:ℝ) (hδ:0≤δ) (hr:0≤r) (hr1:r≤1):
    (volume:Measure UnitTorus2) {z | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤δ}≤
      ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*δ/|ρ*v 0|):=by
  let S:=actualDriftRectangle (ρ*v 0) (ρ*v 1) δ r
  let μ:Measure (UnitAddCircle×UnitAddCircle):=(volume:Measure UnitAddCircle).prod volume
  have hswap:MeasurePreserving (Prod.swap:UnitAddCircle×UnitAddCircle→UnitAddCircle×UnitAddCircle) μ μ:=
    ⟨measurable_snd.prodMk measurable_fst,Measure.prod_swap⟩
  have hcomp:=hswap.comp torusPair_measurePreserving
  have hsub:{z:UnitTorus2 | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤δ}⊆
      (Prod.swap∘torusPair) ⁻¹' S:=by
    intro z hz
    have h0:|actualPrincipalCoord (z 0)|≤physicalMomentumRadius z:=by
      unfold physicalMomentumRadius
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1:|actualPrincipalCoord (z 1)|≤physicalMomentumRadius z:=by
      unfold physicalMomentumRadius
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    change |actualPrincipalCoord (z 1)|≤r ∧ |actualPrincipalCoord (z 0)|≤r ∧
      |(ρ*v 0)*Real.sin (actualPrincipalCoord (z 0))+(ρ*v 1)*Real.sin (actualPrincipalCoord (z 1))|≤δ
    refine ⟨h1.trans hz.1,h0.trans hz.1,?_⟩
    convert hz.2 using 2
    unfold actualReferenceFiberDrift;rw [Fin.sum_univ_two];ring
  apply (measure_mono hsub).trans
  rw [hcomp.measure_preimage (actualDriftRectangle_measurable _ _ _ _).nullMeasurableSet]
  exact actualDriftRectangle_measure _ _ δ r hA hδ hr hr1

theorem actualDegreeOneDriftRadiusStripAreaBoth (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ)
    (hv:∃i,v i≠0) (δ r:ℝ) (hδ:0≤δ) (hr:0≤r) (hr1:r≤1):
    ∃A:ℝ,0<A ∧ A= max |ρ*v 0| |ρ*v 1| ∧
    (volume:Measure UnitTorus2) {z | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤δ}≤
      ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*δ/A):=by
  have hpos:0<max |ρ*v 0| |ρ*v 1|:=by
    obtain ⟨i,hi⟩:=hv
    fin_cases i
    · exact (abs_pos.mpr (mul_ne_zero hρ.ne' hi)).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr (mul_ne_zero hρ.ne' hi)).trans_le (le_max_right _ _)
  refine ⟨_,hpos,rfl,?_⟩
  by_cases h:|ρ*v 0|≤|ρ*v 1|
  · rw [max_eq_right h] at hpos ⊢
    exact actualDegreeOneDriftRadiusStripArea ρ v (abs_pos.mp hpos) δ r hδ hr hr1
  · rw [max_eq_left (le_of_not_ge h)] at hpos ⊢
    exact actualDegreeOneDriftRadiusStripAreaFirst ρ v (abs_pos.mp hpos) δ r hδ hr hr1

#print axioms actualDegreeOneDriftRadiusStripAreaFirst
#print axioms actualDegreeOneDriftRadiusStripAreaBoth
end
end ASEPTwoPin
