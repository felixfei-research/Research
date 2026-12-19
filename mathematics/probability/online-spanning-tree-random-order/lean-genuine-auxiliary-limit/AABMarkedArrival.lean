import AABArrivalCompensator

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

def offerLaw : Measure (ℝ × ℝ) := unitUniform.prod unitUniform

instance offerLaw_probability : IsProbabilityMeasure offerLaw :=
  inferInstanceAs (IsProbabilityMeasure (unitUniform.prod unitUniform))

def genuineMarkedArrival (E : Type*) [Fintype E] : Measure (E → ℝ × ℝ) :=
  Measure.pi (fun _ => offerLaw)

instance genuineMarkedArrival_probability (E : Type*) [Fintype E] :
    IsProbabilityMeasure (genuineMarkedArrival E) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : E => offerLaw))

def unseenOffer (t : ℝ) : Set (ℝ × ℝ) := Ioi t ×ˢ univ

def seenCensored (t : ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  MeasurableSet s ∧ (unseenOffer t ⊆ s ∨ Disjoint (unseenOffer t) s)

def markPastRect (E : Type*) [Fintype E] (t : ℝ) : Set (Set (E → ℝ × ℝ)) :=
  {S | ∃ V : E → Set (ℝ × ℝ), (∀ i, seenCensored t (V i)) ∧ S = univ.pi V}

def markedPast (E : Type*) [Fintype E] (t : ℝ) : MeasurableSpace (E → ℝ × ℝ) :=
  MeasurableSpace.generateFrom (markPastRect E t)

variable {E : Type*} [Fintype E]

theorem markPastRect_pi (t : ℝ) : IsPiSystem (markPastRect E t) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ _
  refine ⟨fun i => V i ∩ W i,fun i => ⟨(hV i).1.inter (hW i).1,?_⟩,?_⟩
  · rcases (hV i).2 with h | h
    · rcases (hW i).2 with k | k
      · exact Or.inl (subset_inter h k)
      · exact Or.inr (k.mono_right inter_subset_right)
    · exact Or.inr (h.mono_right inter_subset_left)
  · ext u
    simp only [mem_inter_iff,mem_univ_pi]
    exact forall_and.symm

theorem markedPast_le (t : ℝ) : markedPast E t ≤ (inferInstance : MeasurableSpace (E → ℝ × ℝ)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨V,hV,rfl⟩
  exact MeasurableSet.univ_pi fun i => (hV i).1

theorem offer_unseen_mass {t : ℝ} (ht : 0 ≤ t) :
    offerLaw (unseenOffer t) = ENNReal.ofReal (1-t) := by
  rw [offerLaw,unseenOffer,Measure.prod_prod,measure_univ,mul_one,unitUniform_late ht]

theorem constrain_rect_eq {E S : Type*} [DecidableEq E] (V : E → Set S) (e : E)
    (B : Set S) (hB : B ⊆ V e) :
    univ.pi V ∩ (fun u : E → S => u e) ⁻¹' B = univ.pi (Function.update V e B) := by
  ext u
  simp only [mem_inter_iff,mem_univ_pi,mem_preimage]
  constructor
  · rintro ⟨hu,he⟩ i
    by_cases hi : i=e
    · subst i; simpa using he
    · simpa only [Function.update_of_ne hi] using hu i
  · intro hu
    have he : u e ∈ B := by simpa using hu e
    refine ⟨fun i => ?_,he⟩
    by_cases hi : i=e
    · subst i; exact hB he
    · simpa only [Function.update_of_ne hi] using hu i

theorem update_rect_measure (V : E → Set (ℝ × ℝ)) (e : E) (B : Set (ℝ × ℝ)) :
    genuineMarkedArrival E (univ.pi (Function.update V e B)) =
      offerLaw B * ∏ i ∈ Finset.univ.erase e, offerLaw (V i) := by
  rw [genuineMarkedArrival,Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

theorem marker_past_rect_density (e : E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (D : Set (ℝ × ℝ)) (hD : D ⊆ unseenOffer t)
    (C : Set (E → ℝ × ℝ)) (hC : C ∈ markPastRect E t) :
    genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' D) =
      (offerLaw D / ENNReal.ofReal (1-t)) *
        genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' unseenOffer t) := by
  rcases hC with ⟨V,hV,rfl⟩
  rcases (hV e).2 with h | h
  · rw [constrain_rect_eq V e D (hD.trans h),constrain_rect_eq V e (unseenOffer t) h,
      update_rect_measure,update_rect_measure,offer_unseen_mass ht,← mul_assoc,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne' ENNReal.ofReal_ne_top]
  · have he {B : Set (ℝ × ℝ)} (hB : B ⊆ unseenOffer t) :
        univ.pi V ∩ (fun u : E → ℝ × ℝ => u e) ⁻¹' B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,hu'⟩
      exact Set.disjoint_left.mp h (hB hu') (mem_univ_pi.mp hu e)
    rw [he hD,he (subset_refl _),measure_empty,mul_zero]

theorem actual_marker_past_density (e : E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (D : Set (ℝ × ℝ)) (hD : D ⊆ unseenOffer t)
    (C : Set (E → ℝ × ℝ)) (hC : MeasurableSet[markedPast E t] C) :
    genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' D) =
      (offerLaw D / ENNReal.ofReal (1-t)) *
        genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' unseenOffer t) := by
  let m := genuineMarkedArrival E
  let S (B : Set (ℝ × ℝ)) := (fun u : E → ℝ × ℝ => u e) ⁻¹' B
  let c := offerLaw D / ENNReal.ofReal (1-t)
  have hl (T : Set (E → ℝ × ℝ)) (hT : MeasurableSet T) :
      m.restrict (S D) T = m (T ∩ S D) := Measure.restrict_apply hT
  have hr (T : Set (E → ℝ × ℝ)) (hT : MeasurableSet T) :
      (c • m.restrict (S (unseenOffer t))) T = c * m (T ∩ S (unseenOffer t)) := by
    rw [Measure.smul_apply,Measure.restrict_apply hT,smul_eq_mul]
  change m (C ∩ S D) = c * m (C ∩ S (unseenOffer t))
  rw [← hl C (markedPast_le t C hC),← hr C (markedPast_le t C hC)]
  refine ext_on_measurableSpace_of_generate_finite (inferInstance : MeasurableSpace (E → ℝ × ℝ))
    (markPastRect E t) ?_ (markedPast_le t) rfl (markPastRect_pi t) ?_ hC
  · intro T hT
    have hTm := markedPast_le t T (MeasurableSpace.measurableSet_generateFrom hT)
    rw [hl T hTm,hr T hTm]
    exact marker_past_rect_density e ht ht1 D hD T hT
  · rw [hl univ MeasurableSet.univ,hr univ MeasurableSet.univ]
    exact marker_past_rect_density e ht ht1 D hD univ
      ⟨fun _ => univ,fun _ => ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩,by simp⟩

theorem actual_marked_arrival_interval (e : E) {t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ 1) (ht1 : t < 1)
    (B : Set ℝ) (C : Set (E → ℝ × ℝ)) (hC : MeasurableSet[markedPast E t] C) :
    genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' (Ioc t s ×ˢ B)) =
      ((ENNReal.ofReal (s-t) * unitUniform B) / ENNReal.ofReal (1-t)) *
        genuineMarkedArrival E (C ∩ (fun u => u e) ⁻¹' unseenOffer t) := by
  have hD : Ioc t s ×ˢ B ⊆ unseenOffer t := fun _ h => ⟨h.1.1,mem_univ _⟩
  rw [actual_marker_past_density e ht ht1 _ hD C hC,offerLaw,Measure.prod_prod,unitUniform,
    Measure.restrict_apply measurableSet_Ioc]
  have he : Ioc t s ∩ Icc (0:ℝ) 1 = Ioc t s := by
    refine inter_eq_left.mpr ?_
    intro x hx
    exact ⟨ht.trans hx.1.le,hx.2.trans hs⟩
  rw [he,Real.volume_Ioc]

#print axioms actual_marker_past_density
#print axioms actual_marked_arrival_interval
end AABFluid
