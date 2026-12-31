import KlingerAdaptiveCylinder

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe
variable {ι : Type*}

def exposureStream (R : FreshExposure ι) (ω : ι → Bool) (n : ℕ) : Bool :=
  ω (R.site (exposureHistory R ω n))

theorem exposureHistory_measurable_at (R : FreshExposure ι) (n : ℕ) (h : List Bool) :
    MeasurableSet {ω : ι → Bool | exposureHistory R ω n=h} := by
  by_cases he : n=h.length
  · rw [he]; exact exposureHistory_measurableFiber R h
  · have hz : {ω : ι → Bool | exposureHistory R ω n=h}=∅ := by
      ext ω; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro hh
      have := congrArg List.length hh
      rw [exposureHistory_length] at this
      exact he this
    rw [hz]; exact MeasurableSet.empty

theorem exposureStream_measurable_bit (R : FreshExposure ι) (n : ℕ) :
    Measurable (fun ω : ι → Bool => exposureStream R ω n) := by
  intro s hs
  have he : (fun ω : ι → Bool => exposureStream R ω n) ⁻¹' s =
      ⋃ h : List Bool, {ω | exposureHistory R ω n=h} ∩ {ω | ω (R.site h)∈s} := by
    ext ω; simp only [mem_preimage,exposureStream,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨h,he,hh⟩; rwa [he]
  rw [he]
  apply MeasurableSet.iUnion
  intro h
  exact (exposureHistory_measurable_at R n h).inter
    ((measurable_pi_apply (R.site h)) hs)

theorem exposureStream_measurable (R : FreshExposure ι) :
    Measurable (exposureStream R) :=
  measurable_pi_iff.mpr (exposureStream_measurable_bit R)

theorem exposureStream_prefix_list (R : FreshExposure ι) (ω : ι → Bool) (n : ℕ) :
    List.ofFn (vacancyPrefix n (exposureStream R ω))=exposureHistory R ω n := by
  apply List.ext_getElem
  · simp [exposureHistory_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    have hg := exposureHistory_get R ω ⟨i, by simpa [exposureHistory_length] using hj⟩
    exact hg.symm

theorem exposureStream_prefix_singleton_event (R : FreshExposure ι) (n : ℕ) (w : Fin n → Bool) :
    (fun ω => vacancyPrefix n (exposureStream R ω)) ⁻¹' {w} =
      {ω | exposureHistory R ω n=List.ofFn w} := by
  ext ω; simp only [mem_preimage,mem_singleton_iff,mem_setOf_eq]
  rw [←exposureStream_prefix_list]
  constructor
  · intro h; rw [h]
  · intro h; funext j
    have hh := congrArg (fun l : List Bool => l[j.val]?) h
    simpa [List.getElem?_ofFn,j.isLt] using hh

theorem exposureStream_prefix_law (R : FreshExposure ι) (n : ℕ)
    (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw ι p hp).map (fun ω => vacancyPrefix n (exposureStream R ω))
      =vacancyFiniteLaw n p hp := by
  apply Measure.ext_of_singleton
  intro w
  have hm : Measurable (fun ω => vacancyPrefix n (exposureStream R ω)) := (vacancyPrefix_measurable n).comp (exposureStream_measurable R)
  rw [Measure.map_apply hm (measurableSet_singleton _),exposureStream_prefix_singleton_event]
  have hlen : (List.ofFn w).length=n := by simp
  have h := exposureHistory_cylinder_mass R (List.ofFn w) p hp
  conv at h => lhs; rw [hlen]
  rw [h,vacancyFiniteLaw,←Set.univ_pi_singleton,Measure.pi_pi]
  let e : Fin n ≃ Fin (List.ofFn w).length := finCongr hlen.symm
  rw [←Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  simp [e]

#print axioms exposureStream_measurable
#print axioms exposureStream_prefix_list
#print axioms exposureStream_prefix_law
end PushyBethe
