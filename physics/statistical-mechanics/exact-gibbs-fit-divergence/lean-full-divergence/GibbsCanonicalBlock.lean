import GibbsCanonicalFiniteRange
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary
variable {k : ℕ}

theorem canonicalSupport_range (k : ℕ) :
    canonicalSupport (Finset.range k) = Finset.range (k+1) := by
  ext i
  simp only [canonicalSupport,Finset.mem_insert,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (rfl | ⟨j,hj,rfl⟩) <;> omega
  · intro hi
    by_cases h : i=0
    · exact Or.inl h
    · exact Or.inr ⟨i-1,by omega,by omega⟩

def canonicalRangeBlockIndex (i : Fin (k+1)) : canonicalSupport (Finset.range k) :=
  ⟨i.val,by rw [canonicalSupport_range]; exact Finset.mem_range.mpr i.isLt⟩

noncomputable def canonicalBlockTable (k : ℕ) : (Block k→ℝ) →ₗ[ℝ] B1Table (Finset.range k) where
  toFun f := fun b=>(k+1:ℕ)*f (fun i=>b (canonicalRangeBlockIndex i))
  map_add' f g := by funext z; simp [Pi.add_apply,mul_add]
  map_smul' t f := by funext z; simp [Pi.smul_apply,smul_eq_mul]; ring

noncomputable def canonicalBlockInteraction (k : ℕ) : (Block k→ℝ) →ₗ[ℝ] CanonicalB1 :=
  (lp.lsingle (1:ℝ≥0∞) (Finset.range k)).comp (canonicalBlockTable k)

theorem canonicalBlockInteraction_in_range (f : Block k→ℝ) :
    canonicalBlockInteraction k f ∈ canonicalRangeSpace k := by
  apply (canonicalRangeSpace_iff _ _).mpr
  intro i hi
  change (lp.single (1:ℝ≥0∞) (Finset.range k) (canonicalBlockTable k f)) i=0
  have h0 : Finset.range k ∈ canonicalRangeSupports k := by simp [canonicalRangeSupports]
  exact lp.single_apply_ne 1 _ _ (fun he=>hi (he.symm ▸ h0))

theorem canonicalInteraction_density_tsum (D : CanonicalB1) (x : Configuration) :
    (canonicalB1_to_interaction D).density x =
      ∑' S : Finset ℕ, D S (fun j => x (j.val:ℤ)) / (canonicalSupport S).card := by
  change (∑' n : ℕ, (fun S : Finset ℕ =>
    D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card) ((Denumerable.eqv (Finset ℕ)).symm n)) = _
  exact (Denumerable.eqv (Finset ℕ)).symm.tsum_eq
    (fun (S : Finset ℕ) => D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card)

theorem canonicalBlockInteraction_density (f : Block k→ℝ) (x : Configuration) :
    (canonicalB1_to_interaction (canonicalBlockInteraction k f)).density x = f (cut (k+1) x) := by
  rw [canonicalInteraction_density_tsum,tsum_eq_single (Finset.range k)]
  · unfold canonicalBlockInteraction
    rw [LinearMap.comp_apply,lp.lsingle_apply,lp.single_apply_self]
    change ((k+1:ℕ):ℝ)*f (cut (k+1) x)/((canonicalSupport (Finset.range k)).card:ℝ) = _
    rw [canonicalSupport_range,Finset.card_range,mul_div_cancel_left₀ _ (by positivity)]
  · intro i hi
    unfold canonicalBlockInteraction
    rw [LinearMap.comp_apply,lp.lsingle_apply,lp.single_apply_ne _ _ _ hi]
    simp
#print axioms canonicalBlockInteraction_density
end GibbsFit.Binary

