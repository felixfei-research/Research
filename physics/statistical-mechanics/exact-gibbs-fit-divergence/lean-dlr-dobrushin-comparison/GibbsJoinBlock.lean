import GibbsFiniteUnique
import Mathlib.Probability.Kernel.CondDistrib
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary

abbrev Outside (S : Finset ℤ) := {j : ℤ // j ∉ S} → Bool
def blockOutside (S : Finset ℤ) (x : Configuration) : Outside S := fun j=>x j.val
def blockInside (S : Finset ℤ) (x : Configuration) : Word S := fun j=>x j.val
def joinBlock (S : Finset ℤ) (b : Outside S × Word S) : Configuration :=
  fun j=>if hj : j∈S then b.2 ⟨j,hj⟩ else b.1 ⟨j,hj⟩
theorem blockOutside_measurable (S : Finset ℤ) : Measurable (blockOutside S) :=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.val)
theorem blockInside_measurable (S : Finset ℤ) : Measurable (blockInside S) :=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.val)
theorem joinBlock_continuous (S : Finset ℤ) : Continuous (joinBlock S) := by
  apply continuous_pi
  intro j
  by_cases h : j∈S
  · simpa [joinBlock,h] using (continuous_apply (⟨j,h⟩ : S)).comp
      (continuous_snd : Continuous (Prod.snd : Outside S × Word S → Word S))
  · simpa [joinBlock,h] using (continuous_apply (⟨j,h⟩ : {j : ℤ // j∉S})).comp
      (continuous_fst : Continuous (Prod.fst : Outside S × Word S → Outside S))
theorem joinBlock_restore (S : Finset ℤ) (x : Configuration) :
    joinBlock S (blockOutside S x,blockInside S x) = x := by
  funext j
  unfold joinBlock blockOutside blockInside
  split <;> rfl
theorem blockOutside_update (S : Finset ℤ) (i : S) (b : Bool) (x : Configuration) :
    blockOutside S (update x i.val b) = blockOutside S x := by
  funext j
  have h : j.val ≠ i.val := fun he => j.property (he.symm ▸ i.property)
  exact update_of_ne h b x
theorem blockInside_update (S : Finset ℤ) (i : S) (b : Bool) (x : Configuration) :
    blockInside S (update x i.val b) = update (blockInside S x) i b := by
  funext j
  by_cases h : j=i
  · subst j
    simp [blockInside]
  · have hj : j.val ≠ i.val := fun hn=>h (Subtype.ext hn)
    unfold blockInside
    rw [update_of_ne h,update_of_ne hj]
theorem joinBlock_putBlock (S : Finset ℤ) (w : Outside S) (b : Word S) :
    joinBlock S (w,b) = putBlock S (joinBlock S (w,fun _=>false)) b := by
  funext j
  by_cases h : j∈S <;> simp [joinBlock,putBlock,h]

noncomputable def blockConditional (S : Finset ℤ) (ν : Measure Configuration) [IsFiniteMeasure ν] (w : Outside S) :
    Measure (Word S) := condDistrib (blockInside S) (blockOutside S) ν w
theorem lintegral_joinBlock_conditional (S : Finset ℤ) (ν : Measure Configuration)
    [IsProbabilityMeasure ν] (f : Configuration→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,f x ∂ν) =
      ∫⁻ w, ∑ b, f (joinBlock S (w,b))*(blockConditional S ν w {b}) ∂ν.map (blockOutside S) := by
  let g := f ∘ joinBlock S
  have hg : Measurable g := hf.comp (joinBlock_continuous S).measurable
  have hmap : Measurable (fun x => (blockOutside S x,blockInside S x)) :=
    (blockOutside_measurable S).prodMk (blockInside_measurable S)
  have hm : ν.map (fun x => (blockOutside S x, blockInside S x)) =
      (ν.map (blockOutside S)) ⊗ₘ condDistrib (blockInside S) (blockOutside S) ν :=
    (compProd_map_condDistrib (μ:=ν) (X:=blockOutside S) (Y:=blockInside S)
    (blockInside_measurable S).aemeasurable).symm
  calc
    _ = ∫⁻ v,g v ∂ν.map (fun x => (blockOutside S x,blockInside S x)) := by
      rw [lintegral_map hg hmap]
      exact lintegral_congr (fun x=> (congrArg f (joinBlock_restore S x)).symm)
    _ = ∫⁻ w, ∫⁻ b, g (w,b) ∂blockConditional S ν w ∂ν.map (blockOutside S) := by
      rw [hm]
      exact Measure.lintegral_compProd hg
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [lintegral_fintype]
      apply Finset.sum_congr rfl
      intro b _
      rfl
#print axioms lintegral_joinBlock_conditional
end GibbsFit.Binary

