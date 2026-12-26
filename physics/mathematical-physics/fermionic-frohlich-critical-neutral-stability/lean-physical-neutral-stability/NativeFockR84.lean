import NativeFockR83

/-! Joint electron/phonon finite-sector field-density regularity on
the actual compact smooth form core, including its electronic
product derivative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def sectDensityJoint {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (q : U × PhysSpace) : ℝ :=
  sectorFieldDensity (fun z => u (q.1,z)) (fun z => v (q.1,z)) q.2

def sectPairJoint {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (q : (U × PhysSpace) × Sector n) : ℝ :=
  inner ℝ (u (q.1.1,q.2)) (v (q.1.1,Fin.cons q.1.2 q.2))

theorem sect_pair_joint_smooth {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (sectPairJoint u v) := by
  unfold sectPairJoint
  apply ContDiff.inner
  · exact hu.comp (by fun_prop)
  · apply hv.comp
    apply ContDiff.prodMk (by fun_prop)
    rw [contDiff_pi]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using (show ContDiff ℝ 1 (fun q : (U × PhysSpace) × Sector n => q.1.2) by fun_prop)
    · simpa using (show ContDiff ℝ 1 (fun q : (U × PhysSpace) × Sector n => q.2 i) by fun_prop)

theorem sect_pair_joint_compact {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (hc : HasCompactSupport v) : HasCompactSupport (sectPairJoint u v) := by
  let e : U × Sector (n+1) → (U × PhysSpace) × Sector n :=
    fun q => ((q.1,q.2 0),fun i => q.2 i.succ)
  have he : Continuous e := by fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hc.image he)
  intro q hq
  refine ⟨(q.1.1,Fin.cons q.1.2 q.2),subset_tsupport _ ?_,?_⟩
  · intro hz
    exact hq (by simp [sectPairJoint,hz])
  · simp [e]

theorem actual_sector_joint_density_C1 {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ContDiff ℝ 1 (sectDensityJoint u v) ∧ HasCompactSupport (sectDensityJoint u v) ∧
    ∀ q w, fderiv ℝ (sectDensityJoint u v) q w =
      ∫ z, fderiv ℝ (sectPairJoint u v) (q,z) (w,0) ∂ν n := by
  unfold sectDensityJoint sectorFieldDensity
  change ContDiff ℝ 1 (fun q : U × PhysSpace => ∫ z, sectPairJoint u v (q,z) ∂ν n) ∧ _ ∧ _
  simp only [ν,particleVolume_eq_volume]
  exact actual_compact_marginal_smooth volume _ (sect_pair_joint_smooth u v hu hv) (sect_pair_joint_compact u v hc)

def finiteDensityJoint (K : ℕ) (ψ : ∀ n, U × Sector n → E) (q : U × PhysSpace) : ℝ :=
  finiteFieldDensity K (fun n z => ψ n (q.1,z)) q.2

theorem actual_finite_joint_density_C1 (K : ℕ) (ψ : ∀ n, U × Sector n → E)
    (hs : ∀ n ≤ K, ContDiff ℝ 1 (ψ n)) (hc : ∀ n ≤ K, HasCompactSupport (ψ n)) :
    ContDiff ℝ 1 (finiteDensityJoint K ψ) ∧ HasCompactSupport (finiteDensityJoint K ψ) := by
  have H (n : ℕ) (hn : n ∈ Finset.range K) :=
    actual_sector_joint_density_C1 (ψ n) (ψ (n+1))
      (hs _ (Nat.le_of_lt (Finset.mem_range.mp hn))) (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
      (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  change ContDiff ℝ 1 (fun q : U × PhysSpace =>
      2 * ∑ n ∈ Finset.range K, Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) q) ∧ _
  constructor
  · apply contDiff_const.mul
    apply ContDiff.sum
    intro n hn
    exact contDiff_const.mul (H n hn).1
  · unfold finiteDensityJoint finiteFieldDensity
    change HasCompactSupport (fun q : U × PhysSpace =>
      2 * ∑ n ∈ Finset.range K, Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) q)
    apply HasCompactSupport.of_support_subset_isCompact
      (K := ⋃ n ∈ Finset.range K, tsupport (sectDensityJoint (ψ n) (ψ (n+1))))
    · exact (Finset.range K).finite_toSet.isCompact_biUnion fun n hn => (H n hn).2.1
    · intro q hq
      by_contra h
      apply hq
      have hz (n : ℕ) (hn : n ∈ Finset.range K) : sectDensityJoint (ψ n) (ψ (n+1)) q = 0 := by
        by_contra hh
        exact h (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hn,subset_tsupport _ hh⟩⟩)
      change 2 * (∑ n ∈ Finset.range K, Real.sqrt (n+1)*sectDensityJoint (ψ n) (ψ (n+1)) q) = 0
      rw [Finset.sum_eq_zero (fun n hn => by rw [hz n hn,mul_zero]),mul_zero]

end NeutralFrohlichFock
