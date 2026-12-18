import IsotropicSteeringOperatorRange

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ComplexConjugate BigOperators
noncomputable section
namespace IsotropicBorel

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  [TopologicalSpace Y] [T2Space Y] [DiscreteTopology Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [StandardBorelSpace Y]

def rayTraceRe (A : RayMatrix ι) : ℝ := ∑ i,(A i i).re

def isotropicTarget (p : Y → ℝ) (η : ℝ) (P : Y → PureRays ι) (q : Y) : RayMatrix ι :=
  fun i j => p q • ((if i=j then ((1-η)/(Fintype.card ι):ℝ) • (1:ℂ) else 0) + η • (P q).1 i j)

theorem isotropicTarget_hermitian (p : Y → ℝ) (η : ℝ) (P : Y → PureRays ι) (q : Y) :
    RayHermitian (isotropicTarget p η P q) := by
  intro i j
  have h := ray_hermitian (P q) i j
  have hr : ((P q).1 i j).re = ((P q).1 j i).re := by
    simpa using congrArg Complex.re h
  have hi : ((P q).1 i j).im = -((P q).1 j i).im := by
    simpa using congrArg Complex.im h
  unfold isotropicTarget
  apply Complex.ext
  · by_cases e : i=j
    · subst i; simp [Complex.real_smul]
    · simp [e,Ne.symm e,Complex.real_smul,hr]
  · by_cases e : i=j
    · subst i
      have hz : ((P q).1 j j).im=0 := by linarith
      simp [Complex.real_smul,hz]
    · simp [e,Ne.symm e,Complex.real_smul,hi]

theorem rayPair_isotropicTarget (p : Y → ℝ) (η : ℝ) (P : Y → PureRays ι) (q : Y) (A : RayMatrix ι) :
    rayPair A (isotropicTarget p η P q) =
      p q * (((1-η)/(Fintype.card ι):ℝ) * rayTraceRe A + η * rayPair A (P q).1) := by
  classical
  let c : ℝ := (1-η)/(Fintype.card ι)
  have he (i j : ι) :
      (A i j).re * (isotropicTarget p η P q i j).re + (A i j).im * (isotropicTarget p η P q i j).im =
      p q * (c * (if i=j then (A i i).re else 0) +
        η * ((A i j).re*((P q).1 i j).re+(A i j).im*((P q).1 i j).im)) := by
    by_cases h : i=j <;> simp [isotropicTarget,c,h,Complex.real_smul] <;> ring
  unfold rayPair rayTraceRe
  simp only [he]
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp [c,eq_comm]
  left
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]

theorem isotropic_rank_one_parent_support_iff
    (μ : Measure (PureRays ι)) [IsProbabilityMeasure μ]
    (p : Y → ℝ) (η : ℝ) (P : Y → PureRays ι) :
    (∃ κ : Kernel (PureRays ι) Y, IsMarkovKernel κ ∧
      ∀ (q : Y) (i j : ι), isotropicTarget p η P q i j =
        ∫ R,(κ R).real {q} • R.1 i j ∂μ) ↔
    ∀ A : Y → RayMatrix ι, (∀ q,RayHermitian (A q)) →
      (∑ q,p q * (((1-η)/(Fintype.card ι):ℝ) * rayTraceRe (A q) + η * rayPair (A q) (P q).1)) ≤
        ∫ R,finiteOutcomeMax (fun p : PureRays ι × Y=>rayPair (A p.2) p.1.1) R ∂μ := by
  simpa only [rayPair_isotropicTarget] using
    actual_finite_parent_Hermitian_support_iff μ _ (isotropicTarget_hermitian p η P)

#print axioms isotropic_rank_one_parent_support_iff
end IsotropicBorel
