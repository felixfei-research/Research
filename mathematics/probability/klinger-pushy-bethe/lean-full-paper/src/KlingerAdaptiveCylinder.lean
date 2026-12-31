import KlingerAdaptiveExposure

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

variable {ι : Type*}

def siteVacancyLaw (ι : Type*) (p : ℝ≥0) (hp : p≤1) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ => vacancyBernoulli p hp

instance siteVacancyLaw_prob (ι : Type*) (p : ℝ≥0) (hp : p≤1) :
    IsProbabilityMeasure (siteVacancyLaw ι p hp) := by
  unfold siteVacancyLaw
  infer_instance

def historySiteValue (R : FreshExposure ι) (h : List Bool) (a : ι) : Bool := by
  classical
  exact if ha : ∃ j : Fin h.length, fixedHistorySite R h j=a then h.get (Classical.choose ha)
  else false

theorem historySiteValue_exact (R : FreshExposure ι) (h : List Bool) (j : Fin h.length) :
    historySiteValue R h (fixedHistorySite R h j)=h.get j := by
  classical
  unfold historySiteValue
  have he : ∃ k : Fin h.length, fixedHistorySite R h k=fixedHistorySite R h j := ⟨j,rfl⟩
  rw [dif_pos he]
  have hh := fixedHistorySite_injective R h (Classical.choose_spec he)
  rw [hh]

theorem exposureHistory_cylinder (R : FreshExposure ι) (h : List Bool) :
    {ω : ι → Bool | exposureHistory R ω h.length=h} =
      Set.pi (Set.range (fixedHistorySite R h)) (fun a => {historySiteValue R h a}) := by
  ext ω
  rw [mem_setOf_eq,exposureHistory_iff]
  constructor
  · intro he a ha
    obtain ⟨j,rfl⟩ := ha
    rw [mem_singleton_iff,historySiteValue_exact]
    exact he j
  · intro he j
    have hh := he (fixedHistorySite R h j) ⟨j,rfl⟩
    rw [mem_singleton_iff,historySiteValue_exact] at hh
    exact hh

theorem exposureHistory_cylinder_mass (R : FreshExposure ι) (h : List Bool)
    (p : ℝ≥0) (hp : p≤1) :
    siteVacancyLaw ι p hp {ω | exposureHistory R ω h.length=h} =
      ∏ j : Fin h.length, vacancyBernoulli p hp {h.get j} := by
  classical
  let A : Finset ι := Finset.univ.image (fixedHistorySite R h)
  have hA : (A:Set ι)=Set.range (fixedHistorySite R h) := by ext a; simp [A]
  rw [exposureHistory_cylinder,←hA,siteVacancyLaw]
  have he := Measure.infinitePi_pi (μ:=fun (_:ι) => vacancyBernoulli p hp)
    (s:=A) (t:=fun a=>{historySiteValue R h a}) (fun a ha=>measurableSet_singleton _)
  rw [he]
  unfold A
  rw [Finset.prod_image]
  · simp_rw [historySiteValue_exact]
  · exact fun i hi j hj hij => fixedHistorySite_injective R h hij

theorem exposureHistory_measurableFiber (R : FreshExposure ι) (h : List Bool) :
    MeasurableSet {ω : ι → Bool | exposureHistory R ω h.length=h} := by
  rw [exposureHistory_cylinder]
  exact MeasurableSet.pi (Set.toFinite _).countable (fun _ _=>measurableSet_singleton _)

#print axioms exposureHistory_cylinder
#print axioms exposureHistory_cylinder_mass
#print axioms exposureHistory_measurableFiber
end PushyBethe
