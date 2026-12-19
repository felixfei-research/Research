import AABCompensatedPredictable

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def windowVolume (h : ℝ) : Measure ℝ := volume.restrict (Ioc 0 h)

instance windowVolume_finite (h : ℝ) : IsFiniteMeasure (windowVolume h) := by
  constructor
  rw [windowVolume,Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

instance windowVolume_noAtoms (h : ℝ) : NoAtoms (windowVolume h) :=
  inferInstanceAs (NoAtoms ((volume : Measure ℝ).restrict (Ioc 0 h)))

def physicalRateFactor (e : E) (a : ℝ) (u : OfferSample E) : ℝ :=
  if a < (u e).1 then (1-a)⁻¹ else 0

theorem graphArrival_integral (e : E) (h : ℝ) (F : OfferTest E → ℝ)
    (hF : Measurable F) :
    (∫ z,F z ∂graphArrivalMeasure e h) =
      ∫ u, (if (u e).1 ∈ Ioc 0 h then F (markedGraph e u) else 0) ∂genuineMarkedArrival E := by
  have hS : MeasurableSet {z : OfferTest E | z.1 ∈ Ioc 0 h} :=
     measurableSet_Ioc.preimage measurable_fst
  rw [graphArrivalMeasure,← integral_indicator hS,
    integral_map (measurable_markedGraph e).aemeasurable (hF.indicator hS).aestronglyMeasurable]
  simp only [Set.indicator_apply,Set.mem_setOf_eq,markedGraph]

theorem hazardArrival_integral (e : E) {h : ℝ} (hh : h < 1) (F : OfferTest E → ℝ)
    (hI : Integrable (fun z : OfferTest E => physicalRateFactor e z.1 z.2.1 * F z)
      ((windowVolume h).prod ((genuineMarkedArrival E).prod unitUniform))) :
    (∫ z,F z ∂hazardArrivalMeasure e h) =
      ∫ a, (∫ u, physicalRateFactor e a u * (∫ w,F (a,u,w) ∂unitUniform) ∂genuineMarkedArrival E)
        ∂windowVolume h := by
  let m := genuineMarkedArrival E
  let ν := m.prod unitUniform
  let S : Set (OfferTest E) := {z | z.1 ∈ Ioc 0 h}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
  have hR : (volume.prod ν).restrict S = (windowVolume h).prod ν := by
    have hs : S = Ioc 0 h ×ˢ univ := by ext z; simp [S]
    rw [hs]
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  have hlt (z : OfferTest E) : markedHazardDensity e h z < ∞ := by
    by_cases hz : z.1 ∈ Ioc 0 h ∧ z.1 < (z.2.1 e).1
    · have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hh))
      simpa only [markedHazardDensity,Set.indicator_apply,mem_setOf_eq,if_pos hz] using (ENNReal.inv_lt_top.mpr hp)
    · simp only [markedHazardDensity,Set.indicator_apply,mem_setOf_eq,if_neg hz,ENNReal.zero_lt_top]
  have he : (fun z : OfferTest E => (markedHazardDensity e h z).toReal • F z) =
      S.indicator (fun z => physicalRateFactor e z.1 z.2.1 * F z) := by
    funext z
    by_cases hz : z.1 ∈ Ioc 0 h <;> by_cases hT : z.1 < (z.2.1 e).1
    · have h1 := (hz.2.trans_lt hh).le
      simp only [markedHazardDensity,physicalRateFactor,S,Set.indicator_apply,mem_setOf_eq,hz,hT,
        true_and,if_true,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr h1),smul_eq_mul]
    · simp only [markedHazardDensity,physicalRateFactor,S,Set.indicator_apply,mem_setOf_eq,hz,hT,
        true_and,if_true,if_false,ENNReal.toReal_zero,zero_smul,zero_mul]
    · simp only [markedHazardDensity,S,Set.indicator_apply,mem_setOf_eq,hz,false_and,if_false,
        ENNReal.toReal_zero,zero_smul]
    · simp only [markedHazardDensity,S,Set.indicator_apply,mem_setOf_eq,hz,false_and,if_false,
        ENNReal.toReal_zero,zero_smul]
  rw [hazardArrivalMeasure,integral_withDensity_eq_integral_toReal_smul
    (measurable_markedHazardDensity e h) (ae_of_all _ hlt),he,integral_indicator hS]
  change (∫ z in S, physicalRateFactor e z.1 z.2.1 * F z ∂volume.prod ν) = _
  rw [hR]
  rw [integral_prod (μ:=windowVolume h) (ν:=ν) (fun z : OfferTest E =>
    physicalRateFactor e z.1 z.2.1 * F z) hI]
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with a ha
  change (∫ z : OfferSample E × ℝ,physicalRateFactor e a z.1 * F (a,z) ∂ν) = _
  rw [integral_prod _ ha]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  exact integral_const_mul (μ := unitUniform) (physicalRateFactor e a u) (fun w => F (a,u,w))

#print axioms graphArrival_integral
#print axioms hazardArrival_integral
end AABFluid
