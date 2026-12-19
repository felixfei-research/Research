import AABActualShadowCost

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {E : Type*} [Fintype E]

def tapeSubsetBox (I : Finset E) (D : E → Set (ℝ × ℝ)) : Set (OfferSample E) :=
  Set.univ.pi (fun e => if e ∈ I then D e else Set.univ)

def tapeUnseenMask (I : Finset E) (t : ℝ) : Set (OfferSample E) :=
  tapeSubsetBox I (fun _ => unseenOffer t)

def tapeBoxPosteriorFactor (I : Finset E) (D : E → Set (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ∏ e : E, if e ∈ I then offerLaw (D e)/ENNReal.ofReal (1-t) else 1

theorem posterior_box_past_rect (I : Finset E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (D : E → Set (ℝ × ℝ)) (hD : ∀ e ∈ I,D e ⊆ unseenOffer t)
    (C : Set (OfferSample E)) (hC : C ∈ markPastRect E t) :
    genuineMarkedArrival E (C ∩ tapeSubsetBox I D) =
      tapeBoxPosteriorFactor I D t * genuineMarkedArrival E (C ∩ tapeUnseenMask I t) := by
  classical
  rcases hC with ⟨V,hV,rfl⟩
  have hbox (B : E → Set (ℝ × ℝ)) :
      (Set.univ.pi V ∩ tapeSubsetBox I B) =
        Set.univ.pi (fun e => V e ∩ (if e ∈ I then B e else Set.univ)) := by
    ext u
    simp [tapeSubsetBox,Set.mem_univ_pi,forall_and]
  rw [tapeUnseenMask,hbox,hbox]
  unfold genuineMarkedArrival tapeBoxPosteriorFactor
  rw [Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ I
  · simp only [he,if_true]
    rcases (hV e).2 with hp | hd
    · rw [Set.inter_eq_right.mpr (hD e he |>.trans hp),Set.inter_eq_right.mpr hp,offer_unseen_mass ht,
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne' ENNReal.ofReal_ne_top]
    · have h1 : V e ∩ D e = ∅ := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right (hD e he))
      have h2 : V e ∩ unseenOffer t = ∅ := disjoint_iff_inter_eq_empty.mp hd.symm
      rw [h1,h2,measure_empty,mul_zero]
  · simp [he]

theorem actual_joint_future_box_given_natural_past (I : Finset E) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (D : E → Set (ℝ × ℝ)) (hD : ∀ e ∈ I,D e ⊆ unseenOffer t)
    (C : Set (OfferSample E)) (hC : MeasurableSet[markedPast E t] C) :
    genuineMarkedArrival E (C ∩ tapeSubsetBox I D) =
      tapeBoxPosteriorFactor I D t * genuineMarkedArrival E (C ∩ tapeUnseenMask I t) := by
  let m := genuineMarkedArrival E
  let b := tapeBoxPosteriorFactor I D t
  have hl (T : Set (OfferSample E)) (hT : MeasurableSet T) :
      m.restrict (tapeSubsetBox I D) T = m (T ∩ tapeSubsetBox I D) :=
    Measure.restrict_apply hT
  have hr (T : Set (OfferSample E)) (hT : MeasurableSet T) :
      (b • m.restrict (tapeUnseenMask I t)) T = b*m (T ∩ tapeUnseenMask I t) := by
    rw [Measure.smul_apply,Measure.restrict_apply hT,smul_eq_mul]
  change m (C ∩ tapeSubsetBox I D) = b*m (C ∩ tapeUnseenMask I t)
  rw [← hl C (markedPast_le t C hC),← hr C (markedPast_le t C hC)]
  refine ext_on_measurableSpace_of_generate_finite (inferInstance : MeasurableSpace (OfferSample E))
    (markPastRect E t) ?_ (markedPast_le t) rfl (markPastRect_pi t) ?_ hC
  · intro T hT
    have hTm := markedPast_le t T (MeasurableSpace.measurableSet_generateFrom hT)
    rw [hl T hTm,hr T hTm]
    exact posterior_box_past_rect I ht ht1 D hD T hT
  · rw [hl Set.univ MeasurableSet.univ,hr Set.univ MeasurableSet.univ]
    exact posterior_box_past_rect I ht ht1 D hD Set.univ
      ⟨fun _ => Set.univ,fun _ => ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩,by simp⟩

#print axioms actual_joint_future_box_given_natural_past
