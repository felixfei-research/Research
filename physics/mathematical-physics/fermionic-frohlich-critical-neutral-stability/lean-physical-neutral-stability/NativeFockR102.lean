import NativeFockR101

/-! Field scalar overlap and residual expansion on actual finite
sector density. No separate integral is distributed without its
integrability proof. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_field_smeared_integrable (K:ℕ)(ψ:∀ n,Sector n→E)(f:PhysSpace→ℝ)
    (hf:MemLp f 2 volume)(hψ:∀ n≤K,MemLp (ψ n) 2 (ν n)):
    Integrable (fun y=>f y*finiteFieldDensity K ψ y) volume := by
  have h(n:ℕ)(hn:n∈Finset.range K):Integrable (fun y=>f y*sectorFieldDensity (ψ n) (ψ (n+1)) y) volume :=
    sectorField_smeared_integrable f _ _ hf (hψ _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hψ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  have he:(fun y=>f y*finiteFieldDensity K ψ y)=
      fun y=>2*∑ n∈Finset.range K,Real.sqrt (n+1)*(f y*sectorFieldDensity (ψ n) (ψ (n+1)) y):=by
    funext y
    unfold finiteFieldDensity
    rw [←mul_assoc,mul_comm (f y) 2,mul_assoc,Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro n _;ring
  rw [he]
  exact (integrable_finset_sum _ (fun n hn=>(h n hn).const_mul _)).const_mul _

theorem actual_resid_field_expectation (K:ℕ)(u:∀ n,Sector n→E)
    (hu:∀ n≤K,MemLp (u n) 2 (ν n))(hB:∀ n≤K,Bosonic (u n))
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    fieldExpectationActual K (actualResidSum c0 α X) u=
      ∑ i,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
        (∫ y,shortDActual c0 α i l X y*finiteFieldDensity K u y) := by
  rw [physical_finiteField_density K _ u (actual_resid_sum_memLp c0 α hc0 hα X hx) hu hB]
  have hI(i:ι)(l:Fin 3):Integrable (fun y=>shortDActual c0 α i l X y*finiteFieldDensity K u y) volume :=
    actual_field_smeared_integrable K u _ (shortDActual_memLp c0 α hc0 hα X hx i l) hu
  unfold actualResidSum
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>(hI i l).const_mul _))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun l _=>(hI i l).const_mul _)]
  simp_rw [integral_const_mul]

theorem actual_smear_long_scalar (c0 α:ℝ)(hα:0≤α)(X:ι→PhysSpace):
    smearEnergy (fixedLongShift X c0 α)=α*(∫ y,(actualEllSum c0 α X y)^2) := by
  unfold smearEnergy fixedLongShift actualEllSum
  simp_rw [Real.norm_eq_abs,sq_abs,mul_pow]
  rw [Real.sq_sqrt hα]
  rw [integral_const_mul]

theorem actual_scalar_overlap_with_shift (f:PhysSpace→ℝ)(c0 α:ℝ)(X:ι→PhysSpace):
    scalarOverlap f (fixedLongShift X c0 α) = Real.sqrt α*(∫ y,f y*actualEllSum c0 α X y) := by
  unfold scalarOverlap fixedLongShift actualEllSum
  simp_rw [show ∀ y,f y*(Real.sqrt α*∑ j,fixedEll X c0 α j y)=
    Real.sqrt α*(f y*∑ j,fixedEll X c0 α j y) from fun y=>by ring,integral_const_mul]

end NeutralFrohlichFock
