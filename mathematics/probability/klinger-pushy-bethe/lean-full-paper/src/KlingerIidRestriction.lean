import KlingerPhysicalStreamInvariant

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe
variable {ι κ : Type*}

theorem siteLaw_restrict_injection (f : κ→ι) (hf : Function.Injective f)
    (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw ι p hp).map (fun ω i=>ω (f i))=siteVacancyLaw κ p hp := by
  classical
  unfold siteVacancyLaw
  apply Measure.eq_infinitePi
  intro S t ht
  let U := S.image f
  let T : ι→Set Bool := fun a=> if h:∃ i∈S,f i=a then t (Classical.choose h) else Set.univ
  have hT (i : κ) (hi : i∈S) : T (f i)=t i := by
    unfold T
    let h : ∃ j∈S, f j=f i := ⟨i,hi,rfl⟩
    rw [dif_pos h,hf (Classical.choose_spec h).2]
  have he : (fun (ω : ι→Bool) i=>ω (f i)) ⁻¹' Set.pi S t=Set.pi U T := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro h a ha
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
      rw [hT i hi]
      exact h i hi
    · intro h i hi
      simpa only [hT i hi] using h (f i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.pi (Set.toFinite (S:Set κ)).countable ht),he,
    Measure.infinitePi_pi (fun _ : ι=>vacancyBernoulli p hp) (fun a ha=>by
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
      rw [hT i hi]; exact ht i hi)]
  unfold U
  rw [Finset.prod_image]
  · exact Finset.prod_congr rfl (fun i hi=>by rw [hT i hi])
  · exact fun i _ j _ he=>hf he

theorem siteLaw_injective_coordinates (f : κ→ι) (hf : Function.Injective f)
    (p : ℝ≥0) (hp : p≤1) :
    iIndepFun (fun i (ω : ι→Bool)=>ω (f i)) (siteVacancyLaw ι p hp) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mpr
  rw [siteLaw_restrict_injection f hf]
  unfold siteVacancyLaw
  congr
  funext i
  exact (measurePreserving_eval_infinitePi (fun _ : ι=>vacancyBernoulli p hp) (f i)).map_eq.symm

#print axioms siteLaw_restrict_injection
#print axioms siteLaw_injective_coordinates
end PushyBethe
