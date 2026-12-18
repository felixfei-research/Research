import GibbsBlockEnergy
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary

def putBlock (S : Finset ℤ) (x : Configuration) (b : Word S) : Configuration :=
  fun j => if h : j∈S then b ⟨j,h⟩ else x j

theorem putBlock_update (S : Finset ℤ) (x : Configuration) (b : Word S)
    (i : S) (v : Bool) :
    putBlock S x (update b i v) = update (putBlock S x b) i.val v := by
  funext j
  by_cases h : j=i.val
  · subst j
    simp [putBlock,i.property,update_self]
  · rw [update_of_ne h]
    by_cases hj : j∈S
    · rw [putBlock,putBlock,dif_pos hj,dif_pos hj,update_of_ne (fun hh=>h (congrArg Subtype.val hh))]
    · rw [putBlock,putBlock,dif_neg hj,dif_neg hj]

noncomputable def blockBoltzmann (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) (b : Word S) : ℝ :=
  Real.exp (-boundaryEnergy a S (putBlock S x b))/
    (∑ c : Word S, Real.exp (-boundaryEnergy a S (putBlock S x c)))

theorem blockBoltzmann_pos (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) (b : Word S) :
    0<blockBoltzmann a S x b := by
  unfold blockBoltzmann
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty)

theorem blockBoltzmann_sum (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) :
    (∑ b,blockBoltzmann a S x b)=1 := by
  unfold blockBoltzmann
  rw [← Finset.sum_div,div_self]
  exact (Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty).ne'

theorem blockBoltzmann_kernel_is_literal_spec (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (ha0 : a 0=0) (S : Finset ℤ) (x : Configuration) (b : Word S) (i : S) :
    plusKernel (blockBoltzmann a S x) i b =
      generalPairKernel a i.val (putBlock S x b) := by
  rw [plusKernel_formula]
  unfold blockBoltzmann
  let Z := ∑ c : Word S, Real.exp (-boundaryEnergy a S (putBlock S x c))
  have hz : Z ≠ 0 := (Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [← add_div,div_div_div_cancel_right₀ hz]
  rw [putBlock_update,putBlock_update]
  let E0 := boundaryEnergy a S (update (putBlock S x b) i.val false)
  let E1 := boundaryEnergy a S (update (putBlock S x b) i.val true)
  have he : Real.exp (-E1)/(Real.exp (-E0)+Real.exp (-E1)) =
      (1+Real.exp (E1-E0))⁻¹ := by
    rw [Real.exp_sub,Real.exp_neg E0,Real.exp_neg E1]
    have h0 := Real.exp_pos E0
    have h1 := Real.exp_pos E1
    field_simp <;> ring
  change Real.exp (-E1)/(Real.exp (-E0)+Real.exp (-E1)) = _
  rw [he,logistic_inverse_equiv]
  unfold generalPairKernel
  have hE : E1-E0= -(∑' r,generalPairFieldTerm a i.val r (putBlock S x b)) :=
    boundaryEnergy_exact_difference a ha ha0 S i.val i.property _
  rw [hE,neg_neg]
#print axioms blockBoltzmann_kernel_is_literal_spec
end GibbsFit.Binary

