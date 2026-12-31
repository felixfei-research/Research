import KlingerIidRestriction

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe
variable {ι κ : Type*}

def flattenField (w : κ→ι→Bool) (q : κ×ι) : Bool := w q.1 q.2

def curryField (w : κ×ι→Bool) (i : κ) (j : ι) : Bool := w (i,j)

theorem flattenField_measurable : Measurable (flattenField (κ:=κ) (ι:=ι)) := by
  unfold flattenField
  fun_prop

theorem curryField_measurable : Measurable (curryField (κ:=κ) (ι:=ι)) := by
  unfold curryField
  fun_prop

theorem flattenField_law (p : ℝ≥0) (hp : p≤1) :
    (Measure.infinitePi (fun _ : κ=>siteVacancyLaw ι p hp)).map flattenField =
      siteVacancyLaw (κ×ι) p hp := by
  classical
  unfold siteVacancyLaw
  apply Measure.eq_infinitePi
  intro S t ht
  let A := S.image Prod.fst
  let B (i : κ) := (S.filter fun x=>x.1=i).image Prod.snd
  let T (i : κ) : Set (ι→Bool) := Set.pi (B i) (fun j=>t (i,j))
  have hB (i : κ) (j : ι) : j∈B i ↔ (i,j)∈S := by
    simp only [B,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨hab,he⟩,hej⟩
      change a=i at he; change b=j at hej; subst a; subst b; exact hab
    · intro h; exact ⟨(i,j),⟨h,rfl⟩,rfl⟩
  have he : flattenField ⁻¹' Set.pi S t=Set.pi A T := by
    ext w
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,T]
    constructor
    · intro h i hi j hj
      exact h (i,j) ((hB i j).mp hj)
    · intro h x hx
      exact h x.1 (Finset.mem_image_of_mem _ hx) x.2 ((hB x.1 x.2).mpr hx)
  have hT (i : κ) : MeasurableSet (T i) := MeasurableSet.pi
    (Set.toFinite (B i:Set ι)).countable (fun j hj=>ht (i,j) ((hB i j).mp hj))
  rw [Measure.map_apply flattenField_measurable (MeasurableSet.pi (Set.toFinite (S:Set (κ×ι))).countable ht),he,
    Measure.infinitePi_pi _ (fun i _=>hT i)]
  have hinner (i : κ) : (Measure.infinitePi (fun _ : ι=>vacancyBernoulli p hp)) (T i) =
      ∏ j∈B i, vacancyBernoulli p hp (t (i,j)) :=
    Measure.infinitePi_pi _ (fun j hj=>ht (i,j) ((hB i j).mp hj))
  simp_rw [hinner]
  rw [←Finset.prod_sigma A B (fun x : Sigma (fun _ : κ=>ι)=>vacancyBernoulli p hp (t (x.1,x.2)))]
  apply Finset.prod_bij (fun x _=> (x.1,x.2))
  · intro x hx
    exact (hB x.1 x.2).mp (Finset.mem_sigma.mp hx).2
  · intro x hx y hy h
    rcases x with ⟨i,j⟩; rcases y with ⟨i',j'⟩
    simp at h; obtain ⟨rfl,rfl⟩:=h; rfl
  · intro x hx
    exact ⟨⟨x.1,x.2⟩,Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx,(hB x.1 x.2).mpr hx⟩,rfl⟩
  · intro x hx; rfl

theorem curryField_law (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw (κ×ι) p hp).map curryField =
       Measure.infinitePi (fun _ : κ=>siteVacancyLaw ι p hp) := by
  rw [←flattenField_law p hp,Measure.map_map curryField_measurable flattenField_measurable]
  exact Measure.map_id

theorem grouped_injection_law {α : Type*} (f : κ×ι→α) (hf : Function.Injective f)
    (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw α p hp).map (fun ω i j=>ω (f (i,j))) =
      Measure.infinitePi (fun _ : κ=>siteVacancyLaw ι p hp) := by
  rw [←curryField_law p hp,←siteLaw_restrict_injection f hf p hp,Measure.map_map curryField_measurable (by fun_prop)]
  rfl

#print axioms flattenField_law
#print axioms grouped_injection_law
end PushyBethe
