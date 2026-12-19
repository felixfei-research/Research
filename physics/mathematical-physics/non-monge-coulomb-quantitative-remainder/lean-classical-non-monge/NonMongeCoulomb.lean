import NonMongeObstruction
open MeasureTheory Set
open scoped ENNReal
namespace NonMongeCoulomb

variable {S : Type*} [MeasurableSpace S]

noncomputable def pairCost (x y : X) : ℝ≥0∞ := (ENNReal.ofReal (dist x y))⁻¹
noncomputable def coulomb (q : Config) : ℝ≥0∞ :=
  pairCost (f₁ q) (f₂ q) + pairCost (f₁ q) (f₃ q) + pairCost (f₂ q) (f₃ q)
noncomputable def cost (γ : Measure Config) : ℝ≥0∞ := ∫⁻ q, coulomb q ∂γ
def dual (u : X → ℝ) (q : Config) : ℝ := u (f₁ q) + u (f₂ q) + u (f₃ q)

theorem measurable_coulomb : Measurable coulomb := by
  unfold coulomb pairCost
  unfold f₁ f₂ f₃
  fun_prop

theorem measurable_dual {u : X → ℝ} (hu : Measurable u) : Measurable (dual u) :=
  ((hu.comp mf₁).add (hu.comp mf₂)).add (hu.comp mf₃)

def labels (C : Charts S) : Set X := ⋃ i, range (C.site i)
theorem measurable_labels (C : Charts S) : MeasurableSet (labels C) :=
  MeasurableSet.iUnion (measurable_chart_range C)

def feasible (ρ : Measure X) (γ : Measure Config) : Prop :=
  γ.map f₁ = ρ ∧ γ.map f₂ = ρ ∧ γ.map f₃ = ρ

theorem target_on_labels (C : Charts S) (μ : Measure S) : ∀ᵐ x ∂target C μ, x ∈ labels C := by
  have h i : ∀ᵐ x ∂siteMeasure C μ i, x ∈ labels C := by
    apply (ae_map_iff (C.embed i).measurable.aemeasurable (measurable_labels C)).2
    exact Filter.Eventually.of_forall (fun s => mem_iUnion.mpr ⟨i,s,rfl⟩)
  unfold target
  apply Measure.ae_smul_measure
  · simp only [ae_add_measure_iff]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0,h 0⟩,h 0⟩,h 0⟩,h 1⟩,h 1⟩,h 2⟩,h 2⟩,h 3⟩,h 3⟩,h 4⟩,h 4⟩

def inside (C : Charts S) (q : Config) : Prop :=
  f₁ q ∈ labels C ∧ f₂ q ∈ labels C ∧ f₃ q ∈ labels C

theorem feasible_ae_inside (C : Charts S) (μ : Measure S) (γ : Measure Config)
    (hf : feasible (target C μ) γ) : ∀ᵐ q ∂γ, inside C q := by
  have h := target_on_labels C μ
  obtain ⟨h₁,h₂,h₃⟩ := hf
  have hp₁ := (ae_map_iff mf₁.aemeasurable (measurable_labels C)).1 (h₁.symm ▸ h)
  have hp₂ := (ae_map_iff mf₂.aemeasurable (measurable_labels C)).1 (h₂.symm ▸ h)
  have hp₃ := (ae_map_iff mf₃.aemeasurable (measurable_labels C)).1 (h₃.symm ▸ h)
  exact hp₁.and (hp₂.and hp₃)

def patterns : Finset (Fin 5 × Fin 5 × Fin 5) :=
  {(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0),
   (0,3,4),(0,4,3),(3,0,4),(3,4,0),(4,0,3),(4,3,0)}

def contact (C : Charts S) (q : Config) : Prop :=
  ∃ p ∈ patterns, ∃ s : S, pick p.1 p.2.1 p.2.2 C s = q

theorem pattern_second_outer (p : Fin 5 × Fin 5 × Fin 5) (hp : p ∈ patterns)
    (h : p.1 = 0) : p.2.1 ≠ 0 := by
  simp only [patterns,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    subst p <;> first | decide | (exfalso; exact (by decide : (1 : Fin 5) ≠ 0) h) |
      (exfalso; exact (by decide : (2 : Fin 5) ≠ 0) h) |
      (exfalso; exact (by decide : (3 : Fin 5) ≠ 0) h) |
      (exfalso; exact (by decide : (4 : Fin 5) ≠ 0) h)

theorem contact_second_same_base (C : Charts S) {s : S} {r v : X}
    (hc : contact C (C.site 0 s,r,v)) :
    ∃ j : Fin 5, j ≠ 0 ∧ r = C.site j s := by
  obtain ⟨p,hp,x,hx⟩ := hc
  have hi : C.site p.1 x = C.site 0 s := congrArg Prod.fst hx
  have h0 : p.1 = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp (C.disj p.1 0 hn) ⟨x,rfl⟩ ⟨s,hi.symm⟩
  have he : x = s := (C.embed 0).injective (h0 ▸ hi)
  refine ⟨p.2.1, pattern_second_outer p hp h0,?_⟩
  have hj : C.site p.2.1 x = r := congrArg (fun q : Config => q.2.1) hx
  simpa [he] using hj.symm

theorem plan_ae_of_patterns (C : Charts S) (μ : Measure S)
    {P : Config → Prop} (hP : MeasurableSet {q | P q})
    (h : ∀ p ∈ patterns, ∀ s, P (pick p.1 p.2.1 p.2.2 C s)) :
    ∀ᵐ q ∂optimalPlan C μ, P q := by
  have hh (i j k : Fin 5) (hp : (i,j,k) ∈ patterns) :
      ∀ᵐ q ∂law C μ i j k, P q :=
    (ae_map_iff (pick_measurable i j k C).aemeasurable hP).2
      (Filter.Eventually.of_forall (h (i,j,k) hp))
  unfold optimalPlan six
  apply Measure.ae_smul_measure
  simp only [ae_add_measure_iff]
  exact ⟨⟨⟨⟨⟨⟨hh 0 1 2 (by decide),hh 0 2 1 (by decide)⟩,hh 1 0 2 (by decide)⟩,
    hh 1 2 0 (by decide)⟩,hh 2 0 1 (by decide)⟩,hh 2 1 0 (by decide)⟩,
    ⟨⟨⟨⟨⟨hh 0 3 4 (by decide),hh 0 4 3 (by decide)⟩,hh 3 0 4 (by decide)⟩,
    hh 3 4 0 (by decide)⟩,hh 4 0 3 (by decide)⟩,hh 4 3 0 (by decide)⟩⟩

theorem dual_integral (ρ : Measure X) (γ : Measure Config) (hf : feasible ρ γ)
    {u : X → ℝ} (hu : Measurable u) (hi : Integrable u ρ) :
    Integrable (dual u) γ ∧ (∫ q, dual u q ∂γ) = 3*(∫ x,u x ∂ρ) := by
  obtain ⟨h₁,h₂,h₃⟩ := hf
  have hii (f : Config → X) (hm : Measurable f) (hp : γ.map f = ρ) :
      Integrable (u ∘ f) γ := (integrable_map_measure hu.aestronglyMeasurable hm.aemeasurable).1 (hp.symm ▸ hi)
  have he (f : Config → X) (hm : Measurable f) (hp : γ.map f = ρ) :
      (∫ q,u (f q) ∂γ) = ∫ x,u x ∂ρ := by
    rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable, hp]
  have hi₁ := hii _ mf₁ h₁
  have hi₂ := hii _ mf₂ h₂
  have hi₃ := hii _ mf₃ h₃
  refine ⟨(hi₁.add hi₂).add hi₃,?_⟩
  change (∫ q,u (f₁ q)+u (f₂ q)+u (f₃ q) ∂γ) = _
  calc
    _ = ((∫ q,u (f₁ q) ∂γ) + ∫ q,u (f₂ q) ∂γ) + ∫ q,u (f₃ q) ∂γ :=
      (integral_add (hi₁.add hi₂) hi₃).trans (congrArg (· + _) (integral_add hi₁ hi₂))
    _ = _ := by rw [he _ mf₁ h₁,he _ mf₂ h₂,he _ mf₃ h₃]; ring

end NonMongeCoulomb
