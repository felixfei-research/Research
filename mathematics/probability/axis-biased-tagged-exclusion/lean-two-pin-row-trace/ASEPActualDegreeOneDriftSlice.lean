import ASEPActualPalmFullDegreeReferenceUpper
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualSinLocalLower (x y:ℝ) (hx:|x| ≤ 1) (hy:|y| ≤ 1):
    |x-y|/Real.pi≤|Real.sin x-Real.sin y|:=by
  have hl (a b:ℝ) (ha:|a| ≤ 1) (hb:|b| ≤ 1) (hab:b≤a):
      (a-b)/Real.pi≤Real.sin a-Real.sin b:=by
    have hdiff:0≤(a-b)/2:=by linarith
    have hdiff1:(a-b)/2≤Real.pi/2:=by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1,Real.two_le_pi]
    have hsum:|(a+b)/2| ≤ 1:=abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hb).1],by linarith [(abs_le.mp ha).2,(abs_le.mp hb).2]⟩
    have hcos:1/2≤Real.cos ((a+b)/2):=by
      have hsq:= (sq_le_sq₀ (abs_nonneg _) (by norm_num:0≤(1:ℝ))).mpr hsum
      rw [sq_abs] at hsq
      linarith [Real.one_sub_sq_div_two_le_cos (x:=(a+b)/2)]
    have hsin:2/Real.pi*((a-b)/2)≤Real.sin ((a-b)/2):=Real.mul_le_sin hdiff hdiff1
    have hsin0:0≤Real.sin ((a-b)/2):=(mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hdiff).trans hsin
    rw [Real.sin_sub_sin]
    calc
      _=2/Real.pi*((a-b)/2):=by ring
      _≤Real.sin ((a-b)/2):=hsin
      _≤2*Real.sin ((a-b)/2)*Real.cos ((a+b)/2):=by nlinarith [mul_nonneg hsin0 (sub_nonneg.mpr hcos)]
  by_cases h:y≤x
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg ((div_nonneg (sub_nonneg.mpr h) Real.pi_pos.le).trans (hl x y hx hy h))]
    exact hl x y hx hy h
  · have h':x≤y:=le_of_not_ge h
    rw [abs_sub_comm x y,abs_sub_comm (Real.sin x) (Real.sin y),abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg ((div_nonneg (sub_nonneg.mpr h') Real.pi_pos.le).trans (hl y x hy hx h'))]
    exact hl y x hy hx h'

theorem actualPrincipalDiameterMeasure (S:Set UnitAddCircle) (δ:ℝ) (hδ:0≤δ) (hδπ:δ<Real.pi)
    (hdiam:∀x∈S,∀y∈S,|actualPrincipalCoord x-actualPrincipalCoord y| ≤ δ):
    (volume:Measure UnitAddCircle) S≤ENNReal.ofReal (δ/Real.pi):=by
  by_cases hS:S.Nonempty
  · obtain ⟨y,hy⟩:=hS
    let I:=unitToMomentum ⁻¹' momentumBand δ
    have hI:MeasurableSet I:=unitToMomentum.measurable (momentumBand_measurable δ)
    have hIvol:(volume:Measure UnitAddCircle) I=ENNReal.ofReal (δ/Real.pi):=by
      have hv:=actualUnitScaleMPUnit.measure_preimage (momentumBand_measurable δ).nullMeasurableSet
      change (volume:Measure UnitAddCircle) I=AddCircle.haarAddCircle (momentumBand δ) at hv
      rw [hv,←momentumBand_haar δ hδ hδπ]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hsub:S⊆(fun x:UnitAddCircle=>x+(-y)) ⁻¹' I:=by
      intro x hx
      change unitToMomentum (x+(-y))∈momentumBand δ
      refine ⟨actualPrincipalCoord x-actualPrincipalCoord y,abs_le.mp (hdiam x hx y hy),?_⟩
      change ((actualPrincipalCoord x-actualPrincipalCoord y:ℝ):MomentumCircle)=_
      rw [QuotientAddGroup.mk_sub,actualPrincipalCoord_rep,actualPrincipalCoord_rep,unitToMomentum_add,unitToMomentum_neg,sub_eq_add_neg]
    exact (measure_mono hsub).trans_eq ((measure_preimage_add_right volume (-y) I).trans hIvol)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS,measure_empty]
    exact zero_le _

theorem actualDegreeOneDriftSlice (A c δ r:ℝ) (hA:A≠0) (hδ:0≤δ) (hr:r≤1):
    (volume:Measure UnitAddCircle) {z | |actualPrincipalCoord z| ≤ r ∧ |A*Real.sin (actualPrincipalCoord z)+c| ≤ δ}≤
      ENNReal.ofReal (2*δ/|A|):=by
  let S:Set UnitAddCircle:={z | |actualPrincipalCoord z| ≤ r ∧ |A*Real.sin (actualPrincipalCoord z)+c| ≤ δ}
  have hApos:0 < |A|:=abs_pos.mpr hA
  let L:=2*Real.pi*δ/|A|
  have hL:0≤L:=by unfold L;positivity
  by_cases hLπ:L<Real.pi
  · have hdiam:∀x∈S,∀y∈S,|actualPrincipalCoord x-actualPrincipalCoord y| ≤ L:=by
      intro x hx y hy
      have hsin:=actualSinLocalLower (actualPrincipalCoord x) (actualPrincipalCoord y) (hx.1.trans hr) (hy.1.trans hr)
      have hs:|A| * |Real.sin (actualPrincipalCoord x)-Real.sin (actualPrincipalCoord y)| ≤ 2*δ:=by
        rw [←abs_mul,show A*(Real.sin (actualPrincipalCoord x)-Real.sin (actualPrincipalCoord y))=
          (A*Real.sin (actualPrincipalCoord x)+c)-(A*Real.sin (actualPrincipalCoord y)+c) by ring]
        exact (abs_sub _ _).trans (by linarith [hx.2,hy.2])
      have hh:= (mul_le_mul_of_nonneg_left hsin hApos.le).trans hs
      unfold L
      apply (le_div_iff₀ hApos).mpr
      rw [mul_div_assoc'] at hh
      have q:0<Real.pi:=Real.pi_pos
      have hh' := (div_le_iff₀ q).mp hh
      nlinarith only [hh']
    apply (actualPrincipalDiameterMeasure S L hL hLπ hdiam).trans
    apply ENNReal.ofReal_le_ofReal
    unfold L
    field_simp; exact le_rfl
  · have hlarge:1≤2*δ/|A|:=by
      have h:Real.pi≤L:=le_of_not_gt hLπ
      unfold L at h
      have h':Real.pi*|A| ≤ 2*Real.pi*δ:=(le_div_iff₀ hApos).mp h
      apply (le_div_iff₀ hApos).mpr
      by_contra! hbad
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr (show 2*δ < |A| by linarith))]
    exact (measure_mono (subset_univ S)).trans (by rw [measure_univ,←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hlarge)

#print axioms actualSinLocalLower
#print axioms actualPrincipalDiameterMeasure
#print axioms actualDegreeOneDriftSlice
end
end ASEPTwoPin
