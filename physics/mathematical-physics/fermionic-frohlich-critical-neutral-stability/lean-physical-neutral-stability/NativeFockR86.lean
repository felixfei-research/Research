import NativeFockR85

/-! Actual cross-sector field pairing and derivative of electronic
dependent scalar field test. The bosonic symmetry of the electronic
partial is derived, not assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pair_scaled_right {n : ℕ} (p u : Sector n → E) (c : ℝ) :
    pairEnergy p (fun z => c • u z) = c*pairEnergy p u := by
  unfold pairEnergy
  simp_rw [real_inner_smul_right,integral_const_mul]

theorem actual_cross_annihilation_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (p ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hp : ∀ n ≤ K, MemLp (p n) 2 (ν n))
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) :
    (∑ n ∈ Finset.range (K+1), pairEnergy (p n) (shiftedAnAction K f c ψ n)) =
      (∑ n ∈ Finset.range K, pairEnergy (p n) (annihilate f (ψ (n+1)))) +
        c * ∑ n ∈ Finset.range (K+1), pairEnergy (p n) (ψ n) := by
  rw [Finset.sum_range_succ _ K]
  have hk : shiftedAnAction K f c ψ K = fun z => c • ψ K z := by simp [shiftedAnAction]
  rw [hk, pair_scaled_right]
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      pairEnergy (p n) (shiftedAnAction K f c ψ n) =
        pairEnergy (p n) (annihilate f (ψ (n+1))) + c * pairEnergy (p n) (ψ n) := by
    have H := Finset.mem_range.mp hn
    simp only [shiftedAnAction, if_pos H]
    exact pair_add_scaled _ _ _ _ (hp _ H.le)
      (annihilate_memLp f _ hf (hψ _ (Nat.succ_le_of_lt H))) (hψ _ H.le)
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_range_succ _ K, mul_add]
  ring

theorem actual_cross_creation_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (p ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hp : ∀ n ≤ K, MemLp (p n) 2 (ν n))
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (p n)) :
    (∑ n ∈ Finset.range (K+1), pairEnergy (p n) (shiftedCrAction K f c ψ n)) =
      (∑ n ∈ Finset.range K, pairEnergy (ψ n) (annihilate f (p (n+1)))) +
        c * ∑ n ∈ Finset.range (K+1), pairEnergy (p n) (ψ n) := by
  rw [Finset.sum_range_succ' _ K]
  change (∑ n ∈ Finset.range K, pairEnergy (p (n+1)) (shiftedCrAction K f c ψ (n+1))) +
    pairEnergy (p 0) (fun z => c • ψ 0 z) = _
  rw [pair_scaled_right]
  have he (n : ℕ) (hn : n ∈ Finset.range K) :
      pairEnergy (p (n+1)) (shiftedCrAction K f c ψ (n+1)) =
        pairEnergy (ψ n) (annihilate f (p (n+1))) + c * pairEnergy (p (n+1)) (ψ (n+1)) := by
    have H := Finset.mem_range.mp hn
    have h0 := hψ n H.le
    have h1 := hp (n+1) (Nat.succ_le_of_lt H)
    simp only [shiftedCrAction, if_pos H]
    rw [pair_add_scaled _ _ _ _ h1 (create_memLp f _ hf h0) (hψ _ (Nat.succ_le_of_lt H)),
      pairEnergy_comm (p (n+1)) (create f (ψ n)),
      physical_sector_adjoint f _ _ hf h0 h1 (hB _ (Nat.succ_le_of_lt H))]
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib, ←Finset.mul_sum,
    Finset.sum_range_succ' (fun n=>pairEnergy (p n) (ψ n)) K,mul_add]
  ring

theorem actual_cross_field_pair (K : ℕ) (f : PhysSpace → ℝ) (c : ℝ)
    (p ψ : ∀ n, Sector n → E) (hf : MemLp f 2 volume)
    (hp : ∀ n ≤ K, MemLp (p n) 2 (ν n))
    (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (p n)) :
    physical_pairing K f c p ψ =
      (∑ n ∈ Finset.range K, (pairEnergy (ψ n) (annihilate f (p (n+1))) +
        pairEnergy (p n) (annihilate f (ψ (n+1))))) +
        2*c * ∑ n ∈ Finset.range (K+1), pairEnergy (p n) (ψ n) := by
  unfold physical_pairing
  have he (n : ℕ) (hn : n ∈ Finset.range (K+1)) :
      pairEnergy (p n) (shiftedFieldAction K f c ψ n) =
        pairEnergy (p n) (shiftedAnAction K f c ψ n) + pairEnergy (p n) (shiftedCrAction K f c ψ n) :=
    pair_add _ _ _ (hp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (action_annihilator_memLp K f c ψ hf hψ n) (action_creator_memLp K f c ψ hf hψ n)
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,
    actual_cross_annihilation_pair K f c p ψ hf hp hψ,
    actual_cross_creation_pair K f c p ψ hf hp hψ hB,Finset.sum_add_distrib]
  ring

theorem joint_partial_bosonic {n : ℕ} (u : U × Sector n → E) (hu : ContDiff ℝ 1 u)
    (hB : ∀ X, Bosonic (fun z=>u (X,z))) (X w : U) :
    Bosonic (jointPartial u X w) := by
  intro e z
  have hd (z' : Sector n) : HasDerivAt (fun t:ℝ=>u (X+t • w,z')) (jointPartial u X w z') 0 := by
    have h : HasDerivAt (fun t:ℝ => (X+t • w,z')) (w,(0:Sector n)) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:Sector n))).const_add (X,z')) using 1
      all_goals first | (funext t; simp) | simp
    have hd : HasFDerivAt u (fderiv ℝ u (X,z')) (X+(0:ℝ) • w,z') := by
      simpa using (hu.differentiable le_rfl (X,z')).hasFDerivAt
    exact hd.comp_hasDerivAt 0 h
  have he : (fun t:ℝ=>u (X+t • w,z∘e)) = fun t:ℝ=>u (X+t • w,z) := by
    funext t
    exact hB _ e z
  exact (hd (z∘e)).deriv.symm.trans ((congrArg (fun f => deriv f 0) he).trans (hd z).deriv)

theorem sectorField_smeared_integrable {n : ℕ} (f : PhysSpace → ℝ)
    (u : Sector n → E) (v : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (ν n)) (hv : MemLp v 2 (ν (n+1))) :
    Integrable (fun y=> f y * sectorFieldDensity u v y) volume := by
  have H := (sectorField_pair_integrable f u v hf hu hv).integral_prod_left
  convert H using 1
  funext y
  exact (integral_const_mul _ _).symm

/-- The actual electronic directional derivative of the entire
finite-Fock-field scalar density, smeared at fixed physical f, is
twice the cross field pairing against the electronic derivative. -/
theorem actual_smeared_density_electronic_derivative (K : ℕ) (ψ : ∀ n, U × Sector n → E)
    (hs : ∀ n ≤ K, ContDiff ℝ 1 (ψ n)) (hc : ∀ n ≤ K, HasCompactSupport (ψ n))
    (hB : ∀ n ≤ K, ∀ X, Bosonic (fun z=>ψ n (X,z)))
    (X w : U) (f : PhysSpace → ℝ) (hf : MemLp f 2 volume) :
    (∫ y, f y * fderiv ℝ (finiteDensityJoint K ψ) (X,y) (w,0)) =
      2*physical_pairing K f 0 (fun n=>jointPartial (ψ n) X w) (fun n z=>ψ n (X,z)) := by
  let u : ∀ n, Sector n → E := fun n z=>ψ n (X,z)
  let p : ∀ n, Sector n → E := fun n=>jointPartial (ψ n) X w
  have hu (n : ℕ) (hn : n ≤ K) : MemLp (u n) 2 (ν n) := by
    simpa [u,ν,particleVolume_eq_volume] using joint_slice_memLp (ψ n) (hs n hn).continuous (hc n hn) X
  have hp (n : ℕ) (hn : n ≤ K) : MemLp (p n) 2 (ν n) := by
    simpa [p,ν,particleVolume_eq_volume] using joint_partial_memLp (ψ n) (hs n hn) (hc n hn) X w
  have hBp (n : ℕ) (hn : n ≤ K) : Bosonic (p n) := joint_partial_bosonic (ψ n) (hs n hn) (hB n hn) X w
  have hBu (n : ℕ) (hn : n ≤ K) : Bosonic (u n) := hB n hn X
  change _ = 2*physical_pairing K f 0 p u
  rw [actual_cross_field_pair K f 0 p u hf hp hu hBp]
  simp only [mul_zero,zero_mul,add_zero]
  simp_rw [actual_finite_density_electronic_derivative K ψ hs hc X w]
  change (∫ y, f y * (2*∑ n ∈ Finset.range K, Real.sqrt (n+1) *
        (sectorFieldDensity (u n) (p (n+1)) y + sectorFieldDensity (p n) (u (n+1)) y))) = _
  have H1 (n : ℕ) (hn : n ∈ Finset.range K) :=
    sectorField_smeared_integrable f (u n) (p (n+1)) hf (hu _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
       (hp _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  have H2 (n : ℕ) (hn : n ∈ Finset.range K) :=
    sectorField_smeared_integrable f (p n) (u (n+1)) hf (hp _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
       (hu _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  have he : (fun y => f y * (2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*
      (sectorFieldDensity (u n) (p (n+1)) y+sectorFieldDensity (p n) (u (n+1)) y))) =
    fun y => 2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*
      ((f y*sectorFieldDensity (u n) (p (n+1)) y)+(f y*sectorFieldDensity (p n) (u (n+1)) y)) := by
    funext y
    rw [←mul_assoc,mul_comm (f y) 2,mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  have HI (n : ℕ) (hn : n ∈ Finset.range K) : Integrable (fun y => Real.sqrt (n+1)*
      ((f y*sectorFieldDensity (u n) (p (n+1)) y)+(f y*sectorFieldDensity (p n) (u (n+1)) y))) volume :=
    ((H1 n hn).add (H2 n hn)).const_mul _
  rw [he,integral_const_mul, integral_finset_sum _ HI]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul,integral_add (H1 n hn) (H2 n hn),
    physical_sectorField_pair f _ _ hf (hu _ (Nat.le_of_lt (Finset.mem_range.mp hn))) (hp _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hBp _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))),
    physical_sectorField_pair f _ _ hf (hp _ (Nat.le_of_lt (Finset.mem_range.mp hn))) (hu _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hBu _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))]
  ring

end NeutralFrohlichFock
