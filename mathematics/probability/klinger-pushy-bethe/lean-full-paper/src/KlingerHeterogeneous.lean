import KlingerAbstractExtinction

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe
variable {ι κ : Type*}

theorem flattenHeterogeneous_law (μ : κ×ι→Measure Bool) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi (fun i : κ=>Measure.infinitePi (fun j : ι=>μ (i,j)))).map flattenField =
      Measure.infinitePi μ := by
  classical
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
  have hinner (i : κ) : (Measure.infinitePi (fun j : ι=>μ (i,j))) (T i) =
      ∏ j∈B i, μ (i,j) (t (i,j)) :=
    Measure.infinitePi_pi _ (fun j hj=>ht (i,j) ((hB i j).mp hj))
  simp_rw [hinner]
  rw [←Finset.prod_sigma A B (fun x : Sigma (fun _ : κ=>ι)=>μ (x.1,x.2) (t (x.1,x.2)))]
  apply Finset.prod_bij (fun x _=> (x.1,x.2))
  · intro x hx
    exact (hB x.1 x.2).mp (Finset.mem_sigma.mp hx).2
  · intro x hx y hy h
    rcases x with ⟨i,j⟩; rcases y with ⟨i',j'⟩
    simp at h; obtain ⟨rfl,rfl⟩:=h; rfl
  · intro x hx
    exact ⟨⟨x.1,x.2⟩,Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx,(hB x.1 x.2).mpr hx⟩,rfl⟩
  · intro x hx; rfl

theorem curryHeterogeneous_law (μ : κ×ι→Measure Bool) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map curryField =
      Measure.infinitePi (fun i : κ=>Measure.infinitePi (fun j : ι=>μ (i,j))) := by
  rw [←flattenHeterogeneous_law μ,Measure.map_map curryField_measurable flattenField_measurable]
  exact Measure.map_id

#print axioms flattenHeterogeneous_law
#print axioms curryHeterogeneous_law
end PushyBethe
