import IsotropicSteeringFiniteSupport

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContinuousMap ComplexConjugate BigOperators
noncomputable section
namespace IsotropicBorel
variable {ι : Type*} [Fintype ι]

abbrev RayMatrix (ι : Type*) := ι → ι → ℂ
def RayHermitian (A : RayMatrix ι) : Prop := ∀ i j,A i j=conj (A j i)

theorem ray_hermitian (R : PureRays ι) : RayHermitian R.1 := by
  obtain ⟨x,_,hx⟩ := R.2
  rw [← hx]
  intro i j
  simp only [rayProjector,map_mul,Complex.conj_conj,mul_comm]

def rayPair (A P : RayMatrix ι) : ℝ :=
  ∑ i,∑ j,((A i j).re*(P i j).re+(A i j).im*(P i j).im)

def hermitianPart (A : RayMatrix ι) : RayMatrix ι :=
  fun i j=>⟨((A i j).re+(A j i).re)/2,((A i j).im-(A j i).im)/2⟩

theorem hermitianPart_hermitian (A : RayMatrix ι) : RayHermitian (hermitianPart A) := by
  intro i j
  apply Complex.ext <;> simp [hermitianPart] <;> ring

theorem rayPair_hermitianPart (A P : RayMatrix ι) (hP : RayHermitian P) :
    rayPair (hermitianPart A) P = rayPair A P := by
  classical
  have hs (i j : ι) :
      ((hermitianPart A i j).re * (P i j).re + (hermitianPart A i j).im * (P i j).im) =
        ( ((A i j).re*(P i j).re+(A i j).im*(P i j).im) +
          ((A j i).re*(P j i).re+(A j i).im*(P j i).im))/2 := by
    conv_rhs => rw [hP j i]
    simp [hermitianPart,Complex.div_re,Complex.div_im]
    ring
  let f (i j : ι) : ℝ := (A i j).re*(P i j).re+(A i j).im*(P i j).im
  unfold rayPair
  simp_rw [hs,← Finset.sum_div]
  change (∑ i,∑ j,(f i j+f j i))/2 = ∑ i,∑ j,f i j
  simp_rw [Finset.sum_add_distrib]
  rw [show (∑ i,∑ j,f j i) = (∑ i,∑ j,f i j) from Finset.sum_comm]
  ring

theorem rayPair_re_trace_mul (A P : RayMatrix ι) (hA : RayHermitian A) :
    rayPair A P = (∑ i,∑ j,A j i * P i j).re := by
  simp only [rayPair,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_ 
  rw [hA j i]
  simp [Complex.mul_re]

end IsotropicBorel
