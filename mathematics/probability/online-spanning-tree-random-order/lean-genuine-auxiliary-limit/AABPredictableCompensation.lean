import AABPredictableMeasures
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem markedPast_mono : Monotone (markedPast E) := by
  intro t s hts
  apply MeasurableSpace.generateFrom_mono
  rintro _ ⟨V,hV,rfl⟩
  refine ⟨V,fun i => ⟨(hV i).1,?_⟩,rfl⟩
  have hsub : unseenOffer s ⊆ unseenOffer t := fun _ h => ⟨hts.trans_lt h.1,h.2⟩
  rcases (hV i).2 with h | h
  · exact Or.inl (hsub.trans h)
  · exact Or.inr (h.mono_left hsub)

def predictableRects (E : Type*) [Fintype E] (h : ℝ) : Set (Set (OfferTest E)) :=
  {R | ∃ t s : ℝ, 0 ≤ t ∧ s ≤ h ∧ ∃ C : Set (OfferSample E), ∃ B : Set ℝ,
     MeasurableSet[markedPast E t] C ∧ MeasurableSet B ∧ R = Ioc t s ×ˢ (C ×ˢ B)}

def offerPredictable (E : Type*) [Fintype E] (h : ℝ) : MeasurableSpace (OfferTest E) :=
  MeasurableSpace.generateFrom (predictableRects E h)

theorem predictableRects_pi (h : ℝ) : IsPiSystem (predictableRects E h) := by
  rintro _ ⟨t,s,ht,hs,C,B,hC,hB,rfl⟩ _ ⟨u,v,hu,hv,D,A,hD,hA,rfl⟩ _
  refine ⟨max t u,min s v,ht.trans (le_max_left ..),(min_le_left ..).trans hs,
    C ∩ D,B ∩ A,(markedPast_mono (le_max_left t u) C hC).inter
      (markedPast_mono (le_max_right t u) D hD),hB.inter hA,?_⟩
  ext ⟨a,w,b⟩
  simp only [mem_inter_iff,mem_prod,mem_Ioc,sup_lt_iff,le_inf_iff]
  tauto

theorem offerPredictable_le (h : ℝ) :
    offerPredictable E h ≤ (inferInstance : MeasurableSpace (OfferTest E)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨t,s,_,_,C,B,hC,hB,rfl⟩
  exact measurableSet_Ioc.prod ((markedPast_le t C hC).prod hB)

theorem graph_hazard_on_rect (e : E) {h : ℝ} (hh : h < 1)
    (R : Set (OfferTest E)) (hR : R ∈ predictableRects E h) :
    graphArrivalMeasure e h R = hazardArrivalMeasure e h R := by
  rcases hR with ⟨t,s,ht,hs,C,B,hC,hB,rfl⟩
  by_cases hts : t ≤ s
  · rw [graphArrival_interval e ht hs C (markedPast_le t C hC) B hB,
      hazardArrival_interval e ht hs C (markedPast_le t C hC) B hB]
    exact marked_time_compensator_rectangle e ht hts (hs.trans_lt hh) B C hC
  · simp [Ioc_eq_empty (fun h => hts h.le)]

instance graphArrival_isFiniteMeasure (e : E) (h : ℝ) : IsFiniteMeasure (graphArrivalMeasure e h) := by
  unfold graphArrivalMeasure
  infer_instance

theorem graph_hazard_mass (e : E) {h : ℝ} (_h0 : 0 ≤ h) (hh : h < 1) :
    graphArrivalMeasure e h univ = hazardArrivalMeasure e h univ := by
  let S : Set (OfferTest E) := {z | z.1 ∈ Ioc 0 h}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
  have hp : S ∈ predictableRects E h := by
    refine ⟨0,h,le_rfl,le_rfl,univ,univ,MeasurableSet.univ,MeasurableSet.univ,?_⟩
    ext z
    simp [S]
  have hm := graph_hazard_on_rect e hh S hp
  have hg : graphArrivalMeasure e h univ = graphArrivalMeasure e h S := by
    rw [graphArrivalMeasure,Measure.restrict_apply_univ,Measure.restrict_apply hS,inter_self]
  have hz : hazardArrivalMeasure e h Sᶜ = 0 := by
    rw [hazardArrivalMeasure,withDensity_apply _ hS.compl]
    have H : (∀ᵐ z ∂(volume.prod ((genuineMarkedArrival E).prod unitUniform)).restrict Sᶜ,
          markedHazardDensity e h z = 0) := by
      filter_upwards [ae_restrict_mem hS.compl] with z hz
      have hn : z.1 ∉ Ioc 0 h := hz
      exact Set.indicator_of_notMem (fun hz => hn hz.1) _
    rw [lintegral_congr_ae H,lintegral_zero]
  have hm' : hazardArrivalMeasure e h univ = hazardArrivalMeasure e h S := by
    rw [← union_compl_self S,measure_union disjoint_compl_right hS.compl,hz,add_zero]
  rw [hg,hm',hm]

theorem actual_marked_predictable_compensation (e : E) {h : ℝ} (h0 : 0 ≤ h) (hh : h < 1)
    (R : Set (OfferTest E)) (hR : MeasurableSet[offerPredictable E h] R) :
    graphArrivalMeasure e h R = hazardArrivalMeasure e h R :=
  ext_on_measurableSpace_of_generate_finite inferInstance (predictableRects E h)
    (graph_hazard_on_rect e hh) (offerPredictable_le h) rfl (predictableRects_pi h)
    (graph_hazard_mass e h0 hh) hR

theorem actual_marked_predictable_compensation_lintegral (e : E) {h : ℝ}
    (h0 : 0 ≤ h) (hh : h < 1) (F : OfferTest E → ℝ≥0∞)
    (hF : @Measurable _ _ (offerPredictable E h) _ F) :
    (∫⁻ z,F z ∂graphArrivalMeasure e h) = ∫⁻ z,F z ∂hazardArrivalMeasure e h := by
  let hp := offerPredictable_le (E:=E) h
  have he : (graphArrivalMeasure e h).trim hp = (hazardArrivalMeasure e h).trim hp := by
    apply @Measure.ext _ (offerPredictable E h)
    intro S hS
    rw [trim_measurableSet_eq hp hS,trim_measurableSet_eq hp hS]
    exact actual_marked_predictable_compensation e h0 hh S hS
  rw [← lintegral_trim hp hF,← lintegral_trim hp hF,he]

theorem actual_marked_predictable_compensation_integral (e : E) {h : ℝ}
    (h0 : 0 ≤ h) (hh : h < 1) (F : OfferTest E → ℝ)
    (hF : @StronglyMeasurable _ _ _ (offerPredictable E h) F) :
    (∫ z,F z ∂graphArrivalMeasure e h) = ∫ z,F z ∂hazardArrivalMeasure e h := by
  let hp := offerPredictable_le (E:=E) h
  have he : (graphArrivalMeasure e h).trim hp = (hazardArrivalMeasure e h).trim hp := by
    apply @Measure.ext _ (offerPredictable E h)
    intro S hS
    rw [trim_measurableSet_eq hp hS,trim_measurableSet_eq hp hS]
    exact actual_marked_predictable_compensation e h0 hh S hS
  rw [integral_trim hp hF,integral_trim hp hF,he]

/-- The actual time/mark compensation holds after any event in the
past at the start of the interval, for signed predictable increments. -/
theorem actual_conditional_predictable_increment (e : E) {h t s : ℝ}
    (ht : 0 ≤ t) (hs : s ≤ h) (h0 : 0 ≤ h) (hh : h < 1)
    (C : Set (OfferSample E)) (hC : MeasurableSet[markedPast E t] C)
    (F : OfferTest E → ℝ) (hF : @StronglyMeasurable _ _ _ (offerPredictable E h) F) :
    (∫ z in Ioc t s ×ˢ (C ×ˢ (univ : Set ℝ)), F z ∂graphArrivalMeasure e h) =
      ∫ z in Ioc t s ×ˢ (C ×ˢ (univ : Set ℝ)), F z ∂hazardArrivalMeasure e h := by
  let S : Set (OfferTest E) := Ioc t s ×ˢ (C ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet[offerPredictable E h] S :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨t,s,ht,hs,C,univ,hC,MeasurableSet.univ,rfl⟩
  have hSa : MeasurableSet S := offerPredictable_le h S hS
  change (∫ z in S,F z ∂graphArrivalMeasure e h) = ∫ z in S,F z ∂hazardArrivalMeasure e h
  rw [← integral_indicator hSa,← integral_indicator hSa]
  exact actual_marked_predictable_compensation_integral e h0 hh _ (hF.indicator hS)

#print axioms actual_conditional_predictable_increment
#print axioms actual_marked_predictable_compensation_integral
#print axioms actual_marked_predictable_compensation
#print axioms actual_marked_predictable_compensation_lintegral
end AABFluid
