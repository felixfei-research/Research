import GibbsCanonicalPair
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function ProbabilityTheory
namespace GibbsFit.Binary

def baseFreshBond (R : ℕ) : Fin (R+2) := ⟨R+1,by omega⟩
theorem liftBlockLM_comp_exact {R k m : ℕ} (h₁ : R≤k) (h₂ : k≤m) :
    (liftBlockLM h₂).comp (liftBlockLM h₁)=liftBlockLM (h₁.trans h₂) := by
  apply LinearMap.ext
  intro f
  funext b
  rfl

noncomputable def canonicalStageSpace (R m : ℕ) (X : Block m→ℝ) : Submodule ℝ CanonicalB1 :=
    canonicalRangeSpace R ⊔ Submodule.span ℝ {canonicalBlockInteraction m X}
theorem canonicalStageSpace_finite (R m : ℕ) (X : Block m→ℝ) :
    FiniteDimensional ℝ (canonicalStageSpace R m X) := by
  letI := canonicalRangeSpace_finite R
  unfold canonicalStageSpace
  infer_instance

theorem canonicalStageSpace_contained {R m : ℕ} (h : R≤m) (X : Block m→ℝ) :
    canonicalStageSpace R m X ≤ canonicalRangeSpace m := by
  apply sup_le (canonicalRangeSpace_mono h)
  rw [Submodule.span_le,Set.singleton_subset_iff]
  exact canonicalBlockInteraction_in_range X

theorem canonicalStageSpace_image {R m : ℕ} (h : R≤m) (X : Block m→ℝ) :
    (canonicalStageSpace R m X).map (canonicalFiniteEval m) =
      ((⊤ : Submodule ℝ (Block R→ℝ)).map (liftBlockLM h)) ⊔ Submodule.span ℝ {X} := by
  unfold canonicalStageSpace
  rw [Submodule.map_sup,canonicalFiniteEval_range_exact h,Submodule.map_span,
    Set.image_singleton,canonicalFiniteEval_on_block]

noncomputable def canonicalQuotient (D : CanonicalB1) : ℝ :=
    sInf {r : ℝ | ∃ E : CanonicalB1,
      PhysicallyEquivalent (canonicalB1_to_interaction D) (canonicalB1_to_interaction E) ∧ r=‖E‖}
theorem absQuotient_le_canonical (D : CanonicalB1) :
    quotientNorm (canonicalB1_to_interaction D) ≤ canonicalQuotient D := by
  unfold canonicalQuotient
  apply le_csInf
  · exact ⟨‖D‖,D,PhysicallyEquivalent.refl _,rfl⟩
  · rintro _ ⟨E,hE,rfl⟩
    rw [← canonicalB1_norm_exact E]
    exact quotientNorm_le_normB_of_equivalent _ _ hE

theorem PhysicallyEquivalent.symm {D E : AbsInteraction} (h : PhysicallyEquivalent D E) :
    PhysicallyEquivalent E D := by
  obtain ⟨c,hc⟩ := h
  exact ⟨-c,fun ν _ hν =>by linarith [hc ν hν]⟩
theorem quotientNorm_of_equivalence (D E : AbsInteraction) (h : PhysicallyEquivalent D E) :
    quotientNorm D=quotientNorm E := by
  unfold quotientNorm
  congr 1
  ext x
  constructor
  · rintro ⟨F,hF,he⟩
    exact ⟨F,h.symm.trans hF,he⟩
  · rintro ⟨F,hF,he⟩
    exact ⟨F,h.trans hF,he⟩

theorem canonical_fit_full_pair_residual_equiv {m : ℕ} (D : CanonicalB1) (hD : D∈canonicalRangeSpace m)
    (a : PairCoeffs) (ha0 : a 0=0) :
    PhysicallyEquivalent (infinitePairFitResidual (canonicalFiniteEval m D) a (pairCoeffs_summable_abs a))
       (canonicalB1_to_interaction (D-canonicalPairInteraction a)) := by
  refine ⟨0,?_⟩
  intro ν _ hs
  have he (x : Configuration) :
      (infinitePairFitResidual (canonicalFiniteEval m D) a (pairCoeffs_summable_abs a)).density x =
        (canonicalB1_to_interaction (D-canonicalPairInteraction a)).density x := by
    unfold infinitePairFitResidual
    rw [AbsInteraction.merge_density,blockInteraction_density,pairDensity_neg a (pairCoeffs_summable_abs a),← canonicalFiniteEval_density m D hD]
    simp only [← canonicalDensityEval_apply,map_sub]
    rw [canonicalDensityEval_apply (canonicalPairInteraction a) x,
      canonicalPairInteraction_density a ha0]
    ring
  rw [integral_congr_ae (Eventually.of_forall he),sub_self]
#print axioms absQuotient_le_canonical
end GibbsFit.Binary

