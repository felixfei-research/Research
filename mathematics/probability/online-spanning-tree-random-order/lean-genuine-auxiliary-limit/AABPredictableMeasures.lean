import AABMarkedCompensator
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

abbrev OfferSample (E : Type*) := E → ℝ × ℝ
abbrev OfferTest (E : Type*) := ℝ × (OfferSample E × ℝ)

variable {E : Type*} [Fintype E]

def markedGraph (e : E) (u : OfferSample E) : OfferTest E := ((u e).1,u,(u e).2)

omit [Fintype E] in
theorem measurable_markedGraph (e : E) : Measurable (markedGraph e) :=
  (measurable_fst.comp (measurable_pi_apply e)).prodMk
    (measurable_id.prodMk (measurable_snd.comp (measurable_pi_apply e)))

def graphArrivalMeasure (e : E) (h : ℝ) : Measure (OfferTest E) :=
  (genuineMarkedArrival E).map (markedGraph e) |>.restrict {z | z.1 ∈ Ioc 0 h}

def markedHazardDensity (e : E) (h : ℝ) (z : OfferTest E) : ℝ≥0∞ :=
  {z : OfferTest E | z.1 ∈ Ioc 0 h ∧ z.1 < (z.2.1 e).1}.indicator
    (fun x => (ENNReal.ofReal (1-x.1))⁻¹) z

theorem measurable_markedHazardDensity (e : E) (h : ℝ) : Measurable (markedHazardDensity e h) := by
  have hp : MeasurableSet {z : OfferTest E | z.1 ∈ Ioc 0 h ∧ z.1 < (z.2.1 e).1} :=
    (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_lt measurable_fst
      (measurable_fst.comp ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))))
  change Measurable ({z : OfferTest E | z.1 ∈ Ioc 0 h ∧ z.1 < (z.2.1 e).1}.indicator
    (fun x => (ENNReal.ofReal ((1:ℝ)-x.1))⁻¹))
  exact (((measurable_const.sub measurable_fst).ennreal_ofReal).inv).indicator hp

def hazardArrivalMeasure (e : E) (h : ℝ) : Measure (OfferTest E) :=
  (volume.prod ((genuineMarkedArrival E).prod unitUniform)).withDensity (markedHazardDensity e h)

theorem graphArrival_interval (e : E) {h t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ h)
    (C : Set (OfferSample E)) (hC : MeasurableSet C) (B : Set ℝ) (hB : MeasurableSet B) :
    graphArrivalMeasure e h (Ioc t s ×ˢ (C ×ˢ B)) =
      genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' (Ioc t s ×ˢ B)) := by
  rw [graphArrivalMeasure,Measure.restrict_apply (measurableSet_Ioc.prod (hC.prod hB))]
  have hh : (Ioc t s ×ˢ (C ×ˢ B)) ∩ {z : OfferTest E | z.1 ∈ Ioc 0 h} =
      Ioc t s ×ˢ (C ×ˢ B) := by
    apply inter_eq_left.mpr
    rintro ⟨a,u,b⟩ hz
    exact ⟨ht.trans_lt hz.1.1,hz.1.2.trans hs⟩
  rw [hh,Measure.map_apply (measurable_markedGraph e) (measurableSet_Ioc.prod (hC.prod hB))]
  congr 1
  ext u
  change ((u e).1 ∈ Ioc t s ∧ u ∈ C ∧ (u e).2 ∈ B) ↔
    (u ∈ C ∧ (u e).1 ∈ Ioc t s ∧ (u e).2 ∈ B)
  tauto

theorem hazardArrival_interval (e : E) {h t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ h)
    (C : Set (OfferSample E)) (hC : MeasurableSet C) (B : Set ℝ) (hB : MeasurableSet B) :
    hazardArrivalMeasure e h (Ioc t s ×ˢ (C ×ˢ B)) =
      (∫⁻ a in Ioc t s, ∫⁻ u,
        (C ∩ (fun v : OfferSample E => v e) ⁻¹' unseenOffer a).indicator
          (fun _ => (ENNReal.ofReal (1-a))⁻¹) u ∂genuineMarkedArrival E) * unitUniform B := by
  rw [hazardArrivalMeasure,withDensity_apply _ (measurableSet_Ioc.prod (hC.prod hB))]
  rw [setLIntegral_prod _ (measurable_markedHazardDensity e h).aemeasurable]
  have hi (a : ℝ) (ha : a ∈ Ioc t s) :
      (∫⁻ z in C ×ˢ B, markedHazardDensity e h (a,z)
          ∂((genuineMarkedArrival E).prod unitUniform)) =
      (∫⁻ u, (C ∩ (fun v : OfferSample E => v e) ⁻¹' unseenOffer a).indicator
          (fun _ => (ENNReal.ofReal (1-a))⁻¹) u ∂genuineMarkedArrival E) * unitUniform B := by
    have hMa : Measurable (fun z : OfferSample E × ℝ => markedHazardDensity e h (a,z)) :=
      (measurable_markedHazardDensity e h).comp (measurable_const.prodMk measurable_id)
    rw [setLIntegral_prod (fun z : OfferSample E × ℝ => markedHazardDensity e h (a,z)) hMa.aemeasurable]
    have hab : a ∈ Ioc 0 h := ⟨ht.trans_lt ha.1,ha.2.trans hs⟩
    simp only [markedHazardDensity,Set.indicator_apply,mem_setOf_eq,hab,true_and,lintegral_const,Measure.restrict_apply_univ]
    have hU : MeasurableSet {u : OfferSample E | a < (u e).1} :=
      measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply e))
    have hM : Measurable (fun u : OfferSample E => if a < (u e).1 then
        (ENNReal.ofReal (1-a))⁻¹ else 0) := measurable_const.indicator hU
    rw [lintegral_mul_const _ hM, ← lintegral_indicator hC]
    congr 1
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ C <;> by_cases he : a < (u e).1 <;>
      simp [hu,he,unseenOffer]
  have he : (∫⁻ a in Ioc t s, ∫⁻ z in C ×ˢ B,
      markedHazardDensity e h (a,z) ∂((genuineMarkedArrival E).prod unitUniform)) =
      ∫⁻ a in Ioc t s,
      (∫⁻ u, (C ∩ (fun v : OfferSample E => v e) ⁻¹' unseenOffer a).indicator
          (fun _ => (ENNReal.ofReal (1-a))⁻¹) u ∂genuineMarkedArrival E) * unitUniform B := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hi a ha
  rw [he]
  apply lintegral_mul_const
  have hs (a : ℝ) : MeasurableSet (C ∩ (fun v : OfferSample E => v e) ⁻¹' unseenOffer a) :=
    hC.inter ((measurableSet_Ioi.prod MeasurableSet.univ).preimage (measurable_pi_apply e))
  let f (z : ℝ × OfferSample E) :=
    (C ∩ (fun v : OfferSample E => v e) ⁻¹' unseenOffer z.1).indicator
          (fun _ => (ENNReal.ofReal (1-z.1))⁻¹) z.2
  have hf : Measurable f := by
    let S : Set (ℝ × OfferSample E) := {z | z.2 ∈ C ∧ z.1 < (z.2 e).1}
    have hS : MeasurableSet S := (hC.preimage measurable_snd).inter
      (measurableSet_lt measurable_fst (measurable_fst.comp ((measurable_pi_apply e).comp measurable_snd)))
    have hf' : f = S.indicator (fun z => (ENNReal.ofReal (1-z.1))⁻¹) := by
      funext z
      by_cases hz : z.2 ∈ C ∧ z.1 < (z.2 e).1 <;> simp [f,S,unseenOffer,hz]
    rw [hf']
    exact (((measurable_const.sub measurable_fst).ennreal_ofReal).inv).indicator hS
  exact hf.lintegral_prod_right

#print axioms graphArrival_interval
#print axioms hazardArrival_interval
end AABFluid
