import WilsonProductDensity
import WilsonHaar

noncomputable section
namespace WilsonUpper
open MeasureTheory
open scoped BigOperators ENNReal

abbrev plaqueCount (n : ℕ) := Fintype.card (independentPlaquette n)
def coordEquiv (n : ℕ) : Fin (plaqueCount n + 2) ≃ QuotientCoordinate n :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin _).symm finTwoEquiv)

theorem coordEquiv_left (n : ℕ) (i : Fin (plaqueCount n)) :
    coordEquiv n (Fin.castAdd 2 i) = .inl ((Fintype.equivFin (independentPlaquette n)).symm i) := by
  simp [coordEquiv]

theorem coordEquiv_right (n : ℕ) (i : Fin 2) :
    coordEquiv n (Fin.natAdd (plaqueCount n) i) = .inr (finTwoEquiv i) := by
  simp [coordEquiv]

abbrev Rep (n : ℕ) := Fin (plaqueCount n + 2) → ℝ

def circleRep (n : ℕ) (x : Rep n) (i : QuotientCoordinate n) : CircleAngle :=
  (x ((coordEquiv n).symm i) : CircleAngle)

def uniformRep (n : ℕ) : Measure (Rep n) := Measure.pi fun _ => angleLaw 0

theorem circleRep_preserving (n : ℕ) :
    MeasurePreserving (circleRep n) (uniformRep n) (circleProduct (QuotientCoordinate n)) := by
  have reindex := measurePreserving_piCongrLeft
    (fun _ : QuotientCoordinate n => AddCircle.haarAddCircle (T := 2*Real.pi)) (coordEquiv n)
  have H := measurePreserving_pi
    (fun _ : Fin (plaqueCount n + 2) => angleLaw 0)
    (fun _ => (AddCircle.haarAddCircle : Measure CircleAngle))
    (f := fun _ (x : ℝ) => (x : CircleAngle))
    (fun _ => ⟨(AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable, angleLaw_zero_haar⟩)
  convert reindex.comp H using 1
  funext x i
  change (x ((coordEquiv n).symm i) : CircleAngle) = _
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem circleRep_left (n : ℕ) (x : Rep n) (i : Fin (plaqueCount n)) :
    circleRep n x (.inl ((Fintype.equivFin (independentPlaquette n)).symm i)) = (x (Fin.castAdd 2 i) : CircleAngle) := by
  unfold circleRep
  rw [← coordEquiv_left, Equiv.symm_apply_apply]

#print axioms circleRep_preserving
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory
open scoped BigOperators ENNReal

def repProductDensity (n : ℕ) (β : ℝ) (x : Rep n) : ℝ≥0∞ :=
  ∏ i, arcDensity (quotientTemperature (plaqueCount n) β i) (x i)

theorem repProductDensity_meas (n : ℕ) (β : ℝ) : Measurable (repProductDensity n β) :=
  Finset.measurable_prod _ (fun i _ => (ENNReal.measurable_ofReal.comp
    (angleWeight_cont _).measurable).comp (measurable_pi_apply i))

attribute [local instance] angleLaw_isProbability
theorem angleProduct_representative_density (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    angleProduct (quotientTemperature (plaqueCount n) β) =
      normDensity (uniformRep n) (repProductDensity n β) := by
  let w := fun i : Fin (plaqueCount n + 2) => arcDensity (quotientTemperature (plaqueCount n) β i)
  have ht (i : Fin (plaqueCount n+2)) : 0 ≤ quotientTemperature (plaqueCount n) β i ∧
      quotientTemperature (plaqueCount n) β i ≤ β := by
    unfold quotientTemperature
    split <;> simp [hβ]
  have hTop (i : Fin (plaqueCount n+2)) : (∫⁻ x, w i x ∂angleLaw 0) ≠ ⊤ := by
    have leB (x : ℝ) : w i x ≤ ENNReal.ofReal (Real.exp β) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact (mul_le_of_le_one_right (ht i).1 (Real.cos_le_one x)).trans (ht i).2
    have Z := lintegral_mono (μ := angleLaw 0) leB
    rw [lintegral_const,measure_univ,mul_one] at Z
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top Z
  have H (i : Fin (plaqueCount n+2)) : normDensity (angleLaw 0) (w i) =
      angleLaw (quotientTemperature (plaqueCount n) β i) :=
    (angleLaw_eq_weighted_uniform _).symm
  haveI (i : Fin (plaqueCount n+2)) : SigmaFinite (normDensity (angleLaw 0) (w i)) :=
    (H i).symm ▸ inferInstance
  simpa only [H] using normDensity_pi (fun _ => angleLaw 0) w
    (fun i => ENNReal.measurable_ofReal.comp (angleWeight_cont _).measurable) hTop

theorem rep_temperature_sum (n : ℕ) (β : ℝ) (x : Rep n) :
    (∑ i, quotientTemperature (plaqueCount n) β i * Real.cos (x i)) =
      β * ∑ p : independentPlaquette n, circleCos (circleRep n x (.inl p)) := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  have L (i : Fin (plaqueCount n)) :
      quotientTemperature (plaqueCount n) β (Fin.castAdd 2 i) = β := by
    exact if_pos i.isLt
  have R (i : Fin 2) : quotientTemperature (plaqueCount n) β
      (Fin.natAdd (plaqueCount n) i) = 0 := by
    exact if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))
  simp only [L,R,zero_mul,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
  congr 1
  rw [← (Fintype.equivFin (independentPlaquette n)).symm.sum_comp]
  exact Finset.sum_congr rfl (fun i _ => by rw [circleRep_left,circleCos_coe])

#print axioms angleProduct_representative_density
#print axioms rep_temperature_sum
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory
open scoped BigOperators ENNReal
attribute [local instance] angleLaw_isProbability

theorem rep_omitted (n : ℕ) (x : Rep n) :
    (omittedPlaquette (plaqueCount n) x : CircleAngle) =
      -∑ p : independentPlaquette n, circleRep n x (.inl p) := by
  rw [← (Fintype.equivFin (independentPlaquette n)).symm.sum_comp]
  simp only [omittedPlaquette, AddCircle.coe_neg, circleRep_left]
  congr 1
  exact map_sum (QuotientAddGroup.mk' _) _ _

theorem rep_full_density_factor (n : ℕ) (β : ℝ) (x : Rep n) :
    repProductDensity n β x * (quotientTilt (plaqueCount n) β x : ℝ≥0∞) =
      (torusQuotientWeight n β (circleRep n x) : ℝ≥0∞) := by
  have W := rep_temperature_sum n β x
  have Q := congrArg circleCos (rep_omitted n x)
  rw [circleCos_coe] at Q
  unfold repProductDensity arcDensity quotientTilt torusQuotientWeight vonMisesWeight
  change (∏ i, ENNReal.ofReal (Real.exp (_ * Real.cos (x i)))) *
    ENNReal.ofReal (Real.exp (β * Real.cos (omittedPlaquette (plaqueCount n) x))) =
    ENNReal.ofReal (Real.exp (β * _))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, W, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, Q, mul_add]

theorem actual_Wilson_representative_pushforward (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    MeasurePreserving (circleRep n) (wilsonQuotientLaw (plaqueCount n) β)
      (tiltedLaw (circleProduct (QuotientCoordinate n)) (torusQuotientWeight n β)) := by
  let v := repProductDensity n β
  let w := fun x : Rep n => (quotientTilt (plaqueCount n) β x : ℝ≥0∞)
  let U := uniformRep n
  have hv : Measurable v := repProductDensity_meas n β
  have hw : Measurable w := measurable_coe_nnreal_ennreal.comp
    (quotientTilt_bounds (plaqueCount n) β hβ).1
  have H := angleProduct_representative_density n β hβ
  have hp := angleProduct_isProbability (quotientTemperature (plaqueCount n) β)
  have hZ : (∫⁻ x, v x ∂U) ≠ 0 ∧ (∫⁻ x, v x ∂U) ≠ ⊤ := by
    constructor <;> intro E
    · have hV : U.withDensity v = 0 := by
        rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, E]
      have h1 := hp.measure_univ
      rw [H,normDensity,hV,smul_zero,Measure.coe_zero,Pi.zero_apply] at h1
      norm_num at h1
    · have h1 := hp.measure_univ
      rw [H,normDensity,E,ENNReal.inv_top,zero_smul,Measure.coe_zero,Pi.zero_apply] at h1
      norm_num at h1
  have hF : v*w = (fun q => (torusQuotientWeight n β q : ℝ≥0∞)) ∘ circleRep n :=
    funext (rep_full_density_factor n β)
  obtain ⟨hm,hl,hu⟩ := quotientTilt_bounds (plaqueCount n) β hβ
  have bw : BoundedMeasurable (fun x => (quotientTilt (plaqueCount n) β x : ℝ)) :=
    ⟨measurable_subtype_coe.comp hm, Real.exp β, fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hu x⟩
  have bT : BoundedMeasurable (fun q => (torusQuotientWeight n β q : ℝ)) := by
    refine ⟨measurable_subtype_coe.comp (torusQuotientWeight_measurable n β), ?_⟩
    refine ⟨Real.exp (β * ((plaqueCount n : ℝ)+1)), fun q => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), torusQuotientWeight,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hβ
    have g (r : CircleAngle) : circleCos r ≤ 1 := by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective r
      rw [circleCos_coe]
      exact Real.cos_le_one x
    exact add_le_add (by simpa using Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      g (q (.inl p)))) (g _)
  unfold wilsonQuotientLaw
  rw [← normDensity_eq_tiltedLaw _ _ bw, ← normDensity_eq_tiltedLaw _ _ bT, H,
    normDensity_twice U hv hw hZ.1 hZ.2,hF]
  exact normDensity_measure_preserving (circleRep_preserving n)
    (measurable_coe_nnreal_ennreal.comp (torusQuotientWeight_measurable n β))

#print axioms actual_Wilson_representative_pushforward
end WilsonUpper
end
