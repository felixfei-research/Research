import KlingerPhysicalMeasurable

noncomputable section
open Set MeasureTheory
open Classical
namespace PushyBethe

instance boolListMeasurable : MeasurableSpace (List Bool) := ⊤
instance boolListSingleton : MeasurableSingletonClass (List Bool) := ⟨fun _=>trivial⟩
instance siteSumMeasurable : MeasurableSpace (Address ⊕ ℕ) := ⊤
instance siteSumSingleton : MeasurableSingletonClass (Address ⊕ ℕ) := ⟨fun _=>trivial⟩

theorem streamHistory_measurable (n : ℕ) : Measurable (fun w : ℕ→Bool=>streamHistory w n) := by
  exact (measurable_of_countable (fun f : Fin n→Bool=>List.ofFn f)).comp (vacancyPrefix_measurable n)

theorem streamRealization_true_iff (R : FreshExposure (Address ⊕ ℕ)) (w : ℕ→Bool) (a : Address ⊕ ℕ) :
    streamRealization R w a=true ↔ ∃ n,R.site (streamHistory w n)=a ∧ w n=true := by
  unfold streamRealization
  split_ifs with h
  · exact ⟨fun he=>⟨_,Classical.choose_spec h,he⟩,fun ⟨n,hn,hbit⟩=>by
      rw [streamSite_inj R w ((Classical.choose_spec h).trans hn.symm)]
      exact hbit⟩
  · simp [h]
    exact fun n hn=>False.elim (h ⟨n,hn⟩)

theorem streamRealization_measurable (R : FreshExposure (Address ⊕ ℕ)) :
    Measurable (streamRealization R) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_to_countable'
  intro bit
  have hT : MeasurableSet {w | streamRealization R w a=true} := by
    have he : {w | streamRealization R w a=true} =
        ⋃ n, ((fun w=>R.site (streamHistory w n)) ⁻¹' {a}) ∩ ((fun w : ℕ→Bool=>w n) ⁻¹' {true}) := by
      ext w; simp only [mem_setOf_eq,streamRealization_true_iff,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    rw [he]
    exact MeasurableSet.iUnion fun n=>((measurableSet_singleton a).preimage
      ((measurable_of_countable R.site).comp (streamHistory_measurable n))).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply n))
  cases bit
  · have he : (fun w=>streamRealization R w a) ⁻¹' {false}={w | streamRealization R w a=true}ᶜ := by
      ext w; simp
    rw [he]; exact hT.compl
  · exact hT

#print axioms streamRealization_measurable
end PushyBethe
