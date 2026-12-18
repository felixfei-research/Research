import IsotropicSteeringFiniteMomentClosure

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal CompactlySupported ContinuousMap BigOperators
noncomputable section
namespace IsotropicBorel

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

section Maximum
variable [MeasurableSingletonClass Y]
def finiteOutcomeMax (g : X × Y → ℝ) (x : X) : ℝ :=
  (Finset.univ.image (fun y=>g (x,y))).max' (Finset.univ_nonempty.image (fun y=>g (x,y)))

theorem le_finiteOutcomeMax (g : X × Y → ℝ) (p : X × Y) :
    g p ≤ finiteOutcomeMax g p.1 :=
  by
    unfold finiteOutcomeMax
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩

theorem finite_measurable_argmax (g : X × Y → ℝ) (hg : Measurable g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x,g (x,f x)=finiteOutcomeMax g x := by
  classical
  let N := Fintype.card Y
  let e := Fintype.equivFin Y
  let P (x : X) (n : ℕ) : Prop :=
    ∃ hn : n<N, ∀ y, g (x,y) ≤ g (x,e.symm ⟨n,hn⟩)
  have hP (x : X) : ∃ n,P x n := by
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image (fun y:Y=>g (x,y))) (Finset.univ_nonempty.image (fun y=>g (x,y))))
    refine ⟨(e y).val,(e y).isLt,fun z=>?_⟩
    simpa [hy] using le_finiteOutcomeMax g (x,z)
  have hPm (n : ℕ) : MeasurableSet {x|P x n} := by
    by_cases hn : n<N
    · have hE : {x|P x n} = ⋂ y : Y,{x|g (x,y) ≤ g (x,e.symm ⟨n,hn⟩)} := by
        ext x
        simp [P,hn]
      rw [hE]
      exact MeasurableSet.iInter (fun y=>measurableSet_le
        (hg.comp (measurable_id.prodMk measurable_const))
        (hg.comp (measurable_id.prodMk measurable_const)))
    · simp [P,hn]
  let h (x : X) := Nat.find (hP x)
  have hh : Measurable h := measurable_find hP hPm
  let f (x : X) : Y := e.symm ⟨h x,(Nat.find_spec (hP x)).choose⟩
  refine ⟨f,?_ ,fun x=>le_antisymm (le_finiteOutcomeMax g (x,f x)) ?_⟩
  · refine measurable_to_countable' (f:=f) fun y=>?_ 
    have he : f ⁻¹' {y} = h ⁻¹' {(e y).val} := by
      ext x
      change f x=y ↔ h x=(e y).val
      constructor
      · intro H
        simpa [f] using congrArg (fun y => (e y).val) H
      · intro H
        apply e.injective
        simp only [f,Equiv.apply_symm_apply]
        exact Fin.ext H
    rw [he]
    exact hh (measurableSet_singleton _)
  · unfold finiteOutcomeMax
    apply Finset.max'_le
    intro b hb
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact (Nat.find_spec (hP x)).choose_spec y

theorem finite_support_attained [CompactSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : C(X × Y,ℝ)) :
    ∃ ρ ∈ FixedMarginal μ,
      (∫ p,g p ∂ρ) = ∫ x,finiteOutcomeMax g x ∂μ ∧
      ∀ σ ∈ FixedMarginal μ, (∫ p,g p ∂σ) ≤ ∫ x,finiteOutcomeMax g x ∂μ := by
  obtain ⟨f,hf,hmax⟩ := finite_measurable_argmax g g.continuous.measurable
  let F : X → X × Y := fun x=>(x,f x)
  have hF : Measurable F := measurable_id.prodMk hf
  let ρ := μ.map F
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hh : Measurable (finiteOutcomeMax g) := by
    have he : finiteOutcomeMax g = g ∘ F := funext fun x=>(hmax x).symm
    rw [he]
    exact g.continuous.measurable.comp hF
  have hgInt (η : Measure (X × Y)) [IsProbabilityMeasure η] : Integrable g η :=
    g.continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hI : Integrable (finiteOutcomeMax g) μ := by
    have h := (integrable_map_measure g.continuous.aestronglyMeasurable hF.aemeasurable).mp (hgInt ρ)
    exact h.congr (Eventually.of_forall hmax)
  refine ⟨ρ,⟨inferInstance,?_⟩,?_ ,fun σ hσ=>?_⟩
  · change (μ.map F).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hF]
    exact Measure.map_id
  · rw [show ρ=μ.map F from rfl,integral_map hF.aemeasurable g.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hmax)
  · letI := hσ.1
    have hInt : Integrable (finiteOutcomeMax g) (σ.map Prod.fst) := by rwa [hσ.2]
    have hcomp := (integrable_map_measure hh.aestronglyMeasurable measurable_fst.aemeasurable).mp hInt
    calc
      _ ≤ ∫ p,finiteOutcomeMax g p.1 ∂σ :=
        integral_mono (hgInt σ) hcomp (le_finiteOutcomeMax g)
      _ = _ := by
        rw [← integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable,hσ.2]
end Maximum

variable [CompactSpace Y] [MeasurableSingletonClass Y]
def scoreSum {I : Type*} [Fintype I] (φ : I → C(X × Y,ℝ)) (a : I → ℝ) : C(X × Y,ℝ) :=
  ∑ i,a i • φ i

theorem integral_scoreSum {I : Type*} [Fintype I] (φ : I → C(X × Y,ℝ)) (a : I → ℝ)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    (∫ p,scoreSum φ a p ∂ρ) = ∑ i,a i*(∫ p,φ i p ∂ρ) := by
  simp only [scoreSum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · intro i _
    exact (φ i).continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact |>.const_mul _

theorem finite_parent_support_iff {I : Type*} [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : I → C(X × Y,ℝ)) (z : I → ℝ) :
    z∈finiteMomentRange μ φ ↔
      ∀ a : I → ℝ, (∑ i,a i*z i) ≤ ∫ x,finiteOutcomeMax (scoreSum φ a) x ∂μ := by
  classical
  constructor
  · rintro ⟨ρ,hρ,hz⟩ a
    letI := hρ.1
    obtain ⟨_,_,_,h⟩ := finite_support_attained μ (scoreSum φ a)
    simpa [integral_scoreSum,hz] using h ρ hρ
  · intro h
    by_contra hn
    obtain ⟨l,u,hl,hu⟩ := geometric_hahn_banach_closed_point
      (finiteMomentRange_convex μ φ) (finiteMomentRange_closed μ φ) hn
    let a (i : I) := l (Pi.single i 1)
    have hex (v : I → ℝ) : l v = ∑ i,a i*v i := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hsc : Pi.single i (v i) = v i • (Pi.single i (1:ℝ) : I → ℝ) := by
        ext j
        by_cases e : j=i
        · subst j; simp
        · simp [e]
      rw [hsc,map_smul,smul_eq_mul,mul_comm]
    obtain ⟨ρ,hρ,ha,_⟩ := finite_support_attained μ (scoreSum φ a)
    letI := hρ.1
    let q (i : I) := ∫ p,φ i p ∂ρ
    have hq : q ∈ finiteMomentRange μ φ := ⟨ρ,hρ,fun _=>rfl⟩
    have hle : l z ≤ l q := by rw [hex,hex,← integral_scoreSum,ha]; exact h a
    exact (not_lt_of_ge hle) ((hl q hq).trans hu)

#print axioms finite_measurable_argmax
#print axioms finite_support_attained
#print axioms finite_parent_support_iff
end IsotropicBorel
