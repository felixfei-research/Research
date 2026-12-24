import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict

/-! A deterministic transport step for the critical range
occupation identity. The probabilistic derivation of the deterministic
cube mass, the weak-measure Riemann-sum step on each cube, and the
production of the null overlap cover are separate. The hypotheses here
are local measure comparisons for an exhaustion and a countable cover
of actual multiple-fiber images, not the all-Borel conclusion. -/

open Set MeasureTheory
open scoped ENNReal

namespace CriticalRange

noncomputable section

variable {T X : Type*}
variable [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- From individual restricted pushforwards on an exhaustion and a
null target defect, the actual preimage defect has zero parameter
measure. This is derived from the localized maps and positivity of
their multiplier, not from a global occupation hypothesis. -/
theorem occupation_defect_preimage_null_of_local_images
    (μ : Measure T) (η : Measure X) (f : T → X) (hf : Measurable f)
    (J : ℕ → Set T) (hJcover : (⋃ n, J n) = univ)
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hLocal : ∀ n, η.restrict (f '' J n) = c • Measure.map f (μ.restrict (J n)))
    (D : Set X) (hD : MeasurableSet D) (hDzero : η D = 0) :
    μ (f ⁻¹' D) = 0 := by
  have hpieces (n : ℕ) : μ (f ⁻¹' D ∩ J n) = 0 := by
    have h : (η.restrict (f '' J n)) D = (c • Measure.map f (μ.restrict (J n))) D :=
      congrArg (fun η' : Measure X => η' D) (hLocal n)
    rw [Measure.restrict_apply hD, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hf hD, Measure.restrict_apply (hf hD)] at h
    have hsub : η (D ∩ f '' J n) = 0 := measure_mono_null inter_subset_left hDzero
    exact (mul_eq_zero.mp (h.symm.trans hsub)).resolve_left hc
  have heq : f ⁻¹' D = ⋃ n, f ⁻¹' D ∩ J n := by
    ext t
    constructor
    · intro ht
      have hU : t ∈ ⋃ n, J n := by rw [hJcover]; exact mem_univ t
      obtain ⟨n,hn⟩ := mem_iUnion.mp hU
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact hn.1
  rw [heq]
  exact measure_iUnion_null hpieces

/-- An actual, pathwise all-Borel occupation transport. The data needed
are the local restricted pushforward identities, and a Borel null
defect containing every image with two distinct preimages. No global
injectivity is required. The image sets are null-measurable for the
target measure, which is the statement of measurability after
completion without changing the Borel sigma algebra in this file. -/
theorem occupation_identity_of_local_images_and_defect
    (μ : Measure T) (η : Measure X) (f : T → X) (hf : Continuous f)
    (J : ℕ → Set T) (hJ : ∀ n, MeasurableSet (J n))
    (hJmono : Monotone J) (hJcover : (⋃ n, J n) = univ)
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hLocal : ∀ n, η.restrict (f '' J n) = c • Measure.map f (μ.restrict (J n)))
    (D : Set X) (hD : MeasurableSet D) (hDzero : η D = 0)
    (hinj : InjOn f (f ⁻¹' Dᶜ)) :
    ∀ A E, MeasurableSet A → MeasurableSet E →
      NullMeasurableSet ((f '' A) ∩ E) η ∧
      η ((f '' A) ∩ E) = c * μ (A ∩ f ⁻¹' E) := by
  classical
  have hμD : μ (f ⁻¹' D) = 0 :=
    occupation_defect_preimage_null_of_local_images μ η f hf.measurable J hJcover c hc
      hLocal D hD hDzero
  have hBorelImage {S : Set T} (hS : MeasurableSet S) (hsmall : S ⊆ f ⁻¹' Dᶜ) :
      MeasurableSet (f '' S) :=
    hS.image_of_continuousOn_injOn hf.continuousOn (hinj.mono hsmall)
  have hpull {S : Set T} (hsmall : S ⊆ f ⁻¹' Dᶜ) : f ⁻¹' (f '' S) = S := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,hut⟩ := ht
      have hgU : u ∈ f ⁻¹' Dᶜ := hsmall hu
      have hgT : t ∈ f ⁻¹' Dᶜ := by
        change f t ∈ Dᶜ
        rw [← hut]
        exact hgU
      have heq := hinj hgU hgT hut
      rwa [← heq]
    · intro ht
      exact ⟨t, ht, rfl⟩
  intro A E hA hE
  let S : Set T := A ∩ f ⁻¹' E
  let G : Set T := S \ f ⁻¹' D
  let Gₙ : ℕ → Set T := fun n => G ∩ J n
  have hG : MeasurableSet G := (hA.inter (hf.measurable hE)).diff (hf.measurable hD)
  have hOff : G ⊆ f ⁻¹' Dᶜ := fun _ ht => ht.2
  have hGimg : MeasurableSet (f '' G) := hBorelImage hG hOff
  have hGmono : Monotone Gₙ := fun _ _ hab _ ht => ⟨ht.1,hJmono hab ht.2⟩
  have hGunion : (⋃ n, Gₙ n) = G := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact hn.1
    · intro ht
      have hU : t ∈ ⋃ n, J n := by rw [hJcover]; exact mem_univ t
      obtain ⟨n,hn⟩ := mem_iUnion.mp hU
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
  have himono : Monotone (fun n => f '' Gₙ n) := fun _ _ hab => image_mono (hGmono hab)
  have hiunion : (⋃ n, f '' Gₙ n) = f '' G := by rw [← image_iUnion,hGunion]
  have hpiece (n : ℕ) : η (f '' Gₙ n) = c * μ (Gₙ n) := by
    have hgN : MeasurableSet (Gₙ n) := hG.inter (hJ n)
    have hsN : Gₙ n ⊆ f ⁻¹' Dᶜ := fun _ h => hOff h.1
    have hbN : MeasurableSet (f '' Gₙ n) := hBorelImage hgN hsN
    have h : (η.restrict (f '' J n)) (f '' Gₙ n) =
        (c • Measure.map f (μ.restrict (J n))) (f '' Gₙ n) :=
      congrArg (fun η' : Measure X => η' (f '' Gₙ n)) (hLocal n)
    rw [Measure.restrict_apply hbN, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hf.measurable hbN, hpull hsN, Measure.restrict_apply hgN] at h
    rwa [inter_eq_left.mpr (image_mono (show Gₙ n ⊆ J n from inter_subset_right)),
      inter_eq_left.mpr (show Gₙ n ⊆ J n from inter_subset_right)] at h
  have hGood : η (f '' G) = c * μ G := by
    calc
      _ = ⨆ n, η (f '' Gₙ n) := by rw [← hiunion]; exact himono.measure_iUnion
      _ = ⨆ n, c * μ (Gₙ n) := by simp_rw [hpiece]
      _ = c * (⨆ n, μ (Gₙ n)) := by rw [ENNReal.mul_iSup]
      _ = _ := by rw [← hGmono.measure_iUnion, hGunion]
  have hSimg : f '' S = (f '' A) ∩ E := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht.1,rfl⟩,ht.2⟩
    · rintro ⟨⟨t,ht,rfl⟩,htE⟩
      exact ⟨t,⟨ht,htE⟩,rfl⟩
  have hDiff : (f '' S) \ D = f '' G := by
    ext y
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hn⟩
      exact ⟨t,⟨ht,hn⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht.1,rfl⟩,ht.2⟩
  have hI : η ((f '' S) ∩ D) = 0 := measure_mono_null inter_subset_right hDzero
  have hUnion : ((f '' S) \ D) ∪ ((f '' S) ∩ D) = f '' S := by
    ext y
    by_cases h : y ∈ D <;> simp [h]
  have hNullMeas : NullMeasurableSet (f '' S) η := by
    rw [← hUnion, hDiff]
    exact hGimg.nullMeasurableSet.union (NullMeasurableSet.of_null hI)
  have hηS : η (f '' G) = η (f '' S) := by rw [← hDiff]; exact measure_diff_null hDzero
  have hμS : μ G = μ S := measure_diff_null hμD
  rw [← hSimg]
  exact ⟨hNullMeas,hηS.symm.trans (hGood.trans (congrArg (fun x : ℝ≥0∞ => c*x) hμS))⟩

/-- A countable family of null pairwise-overlap image sets suffices;
the genuine separation check says two different parameters are
separated by some cell level, so their common image enters one of
those overlap sets. The same result supplies the target-null
multiple-fiber set and the all-Borel occupation identity. -/
theorem occupation_identity_of_countable_null_image_overlaps
    (μ : Measure T) (η : Measure X) (f : T → X) (hf : Continuous f)
    (J : ℕ → Set T) (hJ : ∀ n, MeasurableSet (J n))
    (hJmono : Monotone J) (hJcover : (⋃ n, J n) = univ)
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hLocal : ∀ n, η.restrict (f '' J n) = c • Measure.map f (μ.restrict (J n)))
    (Dₙ : ℕ → Set X) (hD : ∀ n, MeasurableSet (Dₙ n)) (hnull : ∀ n, η (Dₙ n) = 0)
    (hsep : ∀ u v, u ≠ v → f u = f v → ∃ n, f u ∈ Dₙ n) :
    η {y | ∃ u v, u ≠ v ∧ f u = y ∧ f v = y} = 0 ∧
      ∀ A E, MeasurableSet A → MeasurableSet E →
        NullMeasurableSet ((f '' A) ∩ E) η ∧
        η ((f '' A) ∩ E) = c * μ (A ∩ f ⁻¹' E) := by
  let D : Set X := ⋃ n, Dₙ n
  have hDset : MeasurableSet D := MeasurableSet.iUnion hD
  have hDnull : η D = 0 := measure_iUnion_null hnull
  have hInj : InjOn f (f ⁻¹' Dᶜ) := by
    intro u hu v _ he
    by_contra hne
    obtain ⟨n,hn⟩ := hsep u v hne he
    exact hu (mem_iUnion.mpr ⟨n,hn⟩)
  constructor
  · have hsub : {y : X | ∃ u v, u ≠ v ∧ f u = y ∧ f v = y} ⊆ D := by
      rintro y ⟨u,v,hne,hu,hv⟩
      obtain ⟨n,hn⟩ := hsep u v hne (hu.trans hv.symm)
      exact mem_iUnion.mpr ⟨n,hu ▸ hn⟩
    exact measure_mono_null hsub hDnull
  · exact occupation_identity_of_local_images_and_defect μ η f hf J hJ hJmono
      hJcover c hc hLocal D hDset hDnull hInj

end
end CriticalRange
