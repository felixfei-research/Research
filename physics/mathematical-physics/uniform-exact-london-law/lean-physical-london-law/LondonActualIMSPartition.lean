import LondonActualLowerMain
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each finite coloring of the labeled particles is one true assignment. -/
def imsProduct (χ:I→J→ℝ) (ν:I→J):ℝ:=∏ i,χ i (ν i)

/-- Partial derivative product in a fixed particle coordinate. -/
def imsPartial (χ d:I→J→ℝ) (a:I) (ν:I→J):ℝ:=
  ∏ i,if i=a then d i (ν i) else χ i (ν i)

lemma actual_ims_assignment_factor (v:I→J→ℝ):
    (∑ ν:I→J,∏ i,v i (ν i))=∏ i,∑ j,v i j:=by
  simpa using Finset.sum_prod_piFinset (ι:=I) (Finset.univ:Finset J) v

theorem actual_ims_product_partition (χ:I→J→ℝ)
    (hχ:∀i,∑ j,(χ i j)^2=1):
    ∑ ν:I→J,(imsProduct χ ν)^2=1:=by
  unfold imsProduct
  simp_rw [←Finset.prod_pow]
  rw [actual_ims_assignment_factor (fun i j=>(χ i j)^2)]
  simp [hχ]

theorem actual_ims_product_cross (χ d:I→J→ℝ)
    (hd:∀i,∑ j,χ i j*d i j=0) (a:I):
    ∑ ν:I→J,imsProduct χ ν*imsPartial χ d a ν=0:=by
  unfold imsProduct imsPartial
  simp_rw [←Finset.prod_mul_distrib]
  rw [actual_ims_assignment_factor (fun i j=>χ i j*(if i=a then d i j else χ i j))]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [hd]

theorem actual_ims_product_partial_sq (χ d:I→J→ℝ)
    (hχ:∀i,∑ j,(χ i j)^2=1) (a:I):
    ∑ ν:I→J,(imsPartial χ d a ν)^2=∑j,(d a j)^2:=by
  unfold imsPartial
  simp_rw [←Finset.prod_pow]
  rw [actual_ims_assignment_factor (fun i j=>(if i=a then d i j else χ i j)^2)]
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hi
    simp [hi,hχ]
  · simp

#print axioms actual_ims_assignment_factor
#print axioms actual_ims_product_partition
#print axioms actual_ims_product_cross
#print axioms actual_ims_product_partial_sq
end
end LondonLower
