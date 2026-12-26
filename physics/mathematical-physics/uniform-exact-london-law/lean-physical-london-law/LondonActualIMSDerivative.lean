import LondonActualIMSPartition
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- True partial coordinate line: all other particle cutoffs remain fixed. -/
def imsCoordinateLine (χ:I→J→ℝ) (f:J→ℝ→ℝ) (a:I) (ν:I→J) (t:ℝ):ℝ:=
  f (ν a) t * ∏ i∈Finset.univ.erase a,χ i (ν i)

lemma actual_ims_partial_as_product (χ d:I→J→ℝ) (a:I) (ν:I→J):
    imsPartial χ d a ν=d a (ν a)*∏ i∈Finset.univ.erase a,χ i (ν i):=by
  unfold imsPartial
  rw [←Finset.mul_prod_erase Finset.univ (fun i=>if i=a then d i (ν i) else χ i (ν i)) (Finset.mem_univ a)]
  congr 1
  · simp
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_erase.mp hi).1]

lemma actual_ims_coordinate_line_product (χ:I→J→ℝ) (f:J→ℝ→ℝ) (a:I) (ν:I→J) (t:ℝ):
    imsCoordinateLine χ f a ν t=imsPartial χ (fun _ j=>f j t) a ν:=by
  rw [actual_ims_partial_as_product]
  rfl

lemma actual_ims_coordinate_line_value (χ:I→J→ℝ)(f:J→ℝ→ℝ)(a:I)(ν:I→J)(t:ℝ)
    (hVal:∀j,f j t=χ a j):
    imsCoordinateLine χ f a ν t=imsProduct χ ν:=by
  unfold imsCoordinateLine imsProduct
  rw [hVal]
  exact Finset.mul_prod_erase Finset.univ (fun i=>χ i (ν i)) (Finset.mem_univ a)

theorem actual_ims_partial_derivative (χ d:I→J→ℝ)(f:J→ℝ→ℝ)(a:I)(ν:I→J)(t:ℝ)
    (hd:∀j,HasDerivAt (f j) (d a j) t):
    HasDerivAt (imsCoordinateLine χ f a ν) (imsPartial χ d a ν) t:=by
  rw [actual_ims_partial_as_product]
  exact (hd (ν a)).mul_const _

/-- Differentiation of the actual one-particle squares partition
gives the zero cross factor, rather than assuming it. -/
theorem actual_ims_one_particle_cross (f:J→ℝ→ℝ) (d:J→ℝ) (t:ℝ)
    (hd:∀j,HasDerivAt (f j) (d j) t)
    (hpart:∀u,∑ j,(f j u)^2=1):
    ∑ j,f j t*d j=0:=by
  have H:HasDerivAt (fun u=>∑ j,f j u*f j u) (∑ j,(d j*f j t+f j t*d j)) t:=
    HasDerivAt.fun_sum (fun j _=>(hd j).mul (hd j))
  have H0:(fun u=>∑ j,f j u*f j u)=(fun _=>1):=by
    funext u
    simpa [pow_two] using hpart u
  rw [H0] at H
  have Hz:=H.unique (hasDerivAt_const t (1:ℝ))
  have HE:(∑ j,(d j*f j t+f j t*d j))=2*(∑ j,f j t*d j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [HE] at Hz
  linarith

#print axioms actual_ims_partial_as_product
#print axioms actual_ims_coordinate_line_product
#print axioms actual_ims_coordinate_line_value
#print axioms actual_ims_partial_derivative
#print axioms actual_ims_one_particle_cross
end
end LondonLower
