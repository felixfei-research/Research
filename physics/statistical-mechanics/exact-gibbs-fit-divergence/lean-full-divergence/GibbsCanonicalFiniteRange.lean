import GibbsCanonical
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

def canonicalRangeSupports (R : ℕ) : Finset (Finset ℕ) := (Finset.range R).powerset
theorem exists_canonicalRangeSupports (S : Finset ℕ) : ∃ R, S ∈ canonicalRangeSupports R := by
  classical
  obtain ⟨R,hR⟩ := S.bddAbove
  refine ⟨R+1,?_⟩
  simp only [canonicalRangeSupports,Finset.mem_powerset,Finset.subset_iff,Finset.mem_range]
  intro i hi
  have h := hR hi
  omega

theorem canonicalRangeSupports_mono {R T : ℕ} (h : R≤T) :
    canonicalRangeSupports R ⊆ canonicalRangeSupports T :=
  Finset.powerset_mono.mpr (Finset.range_mono h)

noncomputable def canonicalRangeMap (R : ℕ) :
    (∀ i : canonicalRangeSupports R, B1Table i.val) →ₗ[ℝ] CanonicalB1 :=
  ∑ i : canonicalRangeSupports R, (lp.lsingle (1:ℝ≥0∞) i.val).comp (LinearMap.proj i)

noncomputable def canonicalRangeSpace (R : ℕ) : Submodule ℝ CanonicalB1 :=
  LinearMap.range (canonicalRangeMap R)

theorem canonicalRangeMap_apply (R : ℕ) (c : ∀ i : canonicalRangeSupports R,B1Table i.val) :
    canonicalRangeMap R c = ∑ i : canonicalRangeSupports R, lp.single (1:ℝ≥0∞) i.val (c i) := by
  simp [canonicalRangeMap,lp.lsingle]

theorem canonicalRangeSpace_finite (R : ℕ) : FiniteDimensional ℝ (canonicalRangeSpace R) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (canonicalRangeMap R)))

theorem canonicalRangeSpace_iff (R : ℕ) (D : CanonicalB1) :
    D ∈ canonicalRangeSpace R ↔ ∀ i, i∉canonicalRangeSupports R → D i=0 := by
  classical
  constructor
  · rintro ⟨c,rfl⟩ i hi
    rw [canonicalRangeMap_apply,lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    exact lp.single_apply_ne _ _ (c j) (fun he=>hi (he.symm ▸ j.property))
  · intro h
    let c : ∀ i : canonicalRangeSupports R, B1Table i.val := fun i=>D i.val
    refine ⟨c,?_⟩
    apply Subtype.ext
    funext i
    change (canonicalRangeMap R c) i=D i
    rw [canonicalRangeMap_apply,lp.coeFn_sum,Finset.sum_apply]
    by_cases hi : i ∈ canonicalRangeSupports R
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : canonicalRangeSupports R)]
      · simp [c]
      · intro j _ hj
        exact lp.single_apply_ne _ _ (c j) (fun he=>hj (Subtype.ext he.symm))
      · simp
    · rw [h i hi]
      apply Finset.sum_eq_zero
      intro j _
      exact lp.single_apply_ne _ _ (c j) (fun he=>hi (he.symm ▸ j.property))

theorem canonicalRangeSpace_mono {R T : ℕ} (h : R≤T) :
    canonicalRangeSpace R ≤ canonicalRangeSpace T := by
  intro D hD
  rw [canonicalRangeSpace_iff] at hD ⊢
  exact fun i hi=>hD i (fun hj=>hi (canonicalRangeSupports_mono h hj))

theorem canonicalRange_b1_dense : Dense (⋃ R, (canonicalRangeSpace R : Set CanonicalB1)) := by
  classical
  letI : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩
  refine Metric.dense_iff.mpr ?_
  intro D ε hε
  have ht := (lp.hasSum_single (p:=1) (by simp) D).eventually (Metric.ball_mem_nhds D hε)
  obtain ⟨S,hS⟩ := ht.exists
  let f := ∑ i ∈ S, lp.single (1:ℝ≥0∞) i (D i)
  have hp (i : Finset ℕ) (hi : i∈S) : ∃ R, i∈canonicalRangeSupports R :=
    exists_canonicalRangeSupports i
  choose R hR using hp
  let R₀ := S.attach.sup (fun i=>R i.val i.property)
  have hall (i : Finset ℕ) (hi : i∈S) : i∈canonicalRangeSupports R₀ :=
    canonicalRangeSupports_mono (Finset.le_sup (f:=fun i : S=>R i.val i.property) (Finset.mem_attach S ⟨i,hi⟩))
      (hR i hi)
  refine ⟨f, hS, mem_iUnion.mpr ⟨R₀,(canonicalRangeSpace_iff R₀ f).mpr ?_⟩⟩
  · intro i hi
    unfold f
    rw [lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    exact lp.single_apply_ne _ _ (D a) (fun he=>hi (he.symm ▸ hall a ha))
#print axioms canonicalRange_b1_dense
end GibbsFit.Binary

