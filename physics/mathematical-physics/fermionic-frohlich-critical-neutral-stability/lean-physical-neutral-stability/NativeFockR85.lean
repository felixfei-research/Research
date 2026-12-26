import NativeFockR84

/-! Actual electron-direction product derivative of finite phonon
density, including both adjacent-sector terms. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_joint_pair_electronic_derivative {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (X : U) (w : U) (y : PhysSpace) (z : Sector n) :
    fderiv ℝ (sectPairJoint u v) ((X,y),z) ((w,0),0) =
      inner ℝ (u (X,z)) (jointPartial v X w (Fin.cons y z)) +
      inner ℝ (jointPartial u X w z) (v (X,Fin.cons y z)) := by
  let q : (U × PhysSpace) × Sector n := ((X,y),z)
  let b : (U × PhysSpace) × Sector n := ((w,0),0)
  let e1 : (U × PhysSpace) × Sector n → U × Sector n := fun q => (q.1.1,q.2)
  let e2 : (U × PhysSpace) × Sector n → U × Sector (n+1) := fun q => (q.1.1,Fin.cons q.1.2 q.2)
  -- Compute the derivative along the physical line with all other variables fixed.
  let line : ℝ → (U × PhysSpace) × Sector n := fun t => q+t • b
  have hline : HasDerivAt line b 0 := by
    simpa [line] using (((hasDerivAt_id (0:ℝ)).smul_const b).const_add q)
  have hFd : HasFDerivAt (sectPairJoint u v) (fderiv ℝ (sectPairJoint u v) q) q := ((sect_pair_joint_smooth u v hu hv).differentiable le_rfl q).hasFDerivAt
  have hF : HasDerivAt (fun t => sectPairJoint u v (line t)) (fderiv ℝ (sectPairJoint u v) q b) 0 := by
    have hFd2 : HasFDerivAt (sectPairJoint u v) (fderiv ℝ (sectPairJoint u v) q) (line 0) := by simpa [line] using hFd
    exact hFd2.comp_hasDerivAt 0 hline
  have h1 : HasDerivAt (fun t : ℝ => u (X+t • w,z)) (jointPartial u X w z) 0 := by
    have h : HasDerivAt (fun t:ℝ => (X+t • w,z)) (w,(0:Sector n)) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:Sector n))).const_add (X,z)) using 1
      all_goals first | (funext t; simp) | simp
    have hd : HasFDerivAt u (fderiv ℝ u (X,z)) (X+(0:ℝ) • w,z) := by simpa using (hu.differentiable le_rfl (X,z)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 h
  have h2 : HasDerivAt (fun t : ℝ => v (X+t • w,Fin.cons y z)) (jointPartial v X w (Fin.cons y z)) 0 := by
    have h : HasDerivAt (fun t:ℝ => (X+t • w,Fin.cons y z)) (w,(0:Sector (n+1))) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:Sector (n+1)))).const_add (X,Fin.cons y z)) using 1
      all_goals first | (funext t; simp) | simp
    have hd : HasFDerivAt v (fderiv ℝ v (X,Fin.cons y z)) (X+(0:ℝ) • w,Fin.cons y z) := by simpa using (hv.differentiable le_rfl (X,Fin.cons y z)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 h
  have hpair := HasDerivAt.inner ℝ h1 h2
  have he : (fun t => sectPairJoint u v (line t)) =
      (fun t : ℝ => inner ℝ (u (X+t • w,z)) (v (X+t • w,Fin.cons y z))) := by
    funext t
    simp [sectPairJoint,line,q,b]
  have hh : HasDerivAt (fun t=>sectPairJoint u v (line t))
      (inner ℝ (u (X,z)) (jointPartial v X w (Fin.cons y z))+
       inner ℝ (jointPartial u X w z) (v (X,Fin.cons y z))) 0 := by
    rw [he]
    simpa using hpair
  simpa [q,b,line] using hF.deriv.symm.trans hh.deriv

theorem actual_sector_density_electronic_derivative {n : ℕ} (u : U × Sector n → E) (v : U × Sector (n+1) → E)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (X w : U) (y : PhysSpace) :
    fderiv ℝ (sectDensityJoint u v) (X,y) (w,0) =
      sectorFieldDensity (fun z=>u (X,z)) (jointPartial v X w) y +
      sectorFieldDensity (jointPartial u X w) (fun z=>v (X,z)) y := by
  rw [(actual_sector_joint_density_C1 u v hu hv hcv).2.2]
  simp_rw [actual_joint_pair_electronic_derivative u v hu hv X w y]
  unfold sectorFieldDensity
  have h1 : Integrable (fun z : Sector n => inner ℝ (u (X,z)) (jointPartial v X w (Fin.cons y z))) (ν n) := by
    have hcont1 : Continuous (fun z : Sector n => u (X,z)) := hu.continuous.comp (continuous_const.prodMk continuous_id)
    have hcont2 : Continuous (fun z : Sector n => jointPartial v X w (Fin.cons y z)) := (joint_partial_continuous v hv X w).comp (by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using continuous_const (y:=y)
      · simpa using continuous_apply i)
    have hcont := hcont1.inner (𝕜:=ℝ) hcont2
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (joint_slice_compact u hcu X)
    intro z hz
    by_contra hh
    apply hz
    change inner ℝ (u (X,z)) (jointPartial v X w (Fin.cons y z)) = 0
    rw [show u (X,z) = 0 from by
      by_contra hn
      exact hh (subset_tsupport _ hn)]
    simp
  have h2 : Integrable (fun z : Sector n => inner ℝ (jointPartial u X w z) (v (X,Fin.cons y z))) (ν n) := by
    have hcont1 := joint_partial_continuous u hu X w
    have hcont2 : Continuous (fun z : Sector n => v (X,Fin.cons y z)) := hv.continuous.comp (continuous_const.prodMk (by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using continuous_const (y:=y)
      · simpa using continuous_apply i))
    have hcont := hcont1.inner (𝕜:=ℝ) hcont2
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (joint_partial_compact u hcu X w)
    intro z hz
    by_contra hh
    apply hz
    change inner ℝ (jointPartial u X w z) (v (X,Fin.cons y z)) = 0
    rw [show jointPartial u X w z = 0 from by
      by_contra hn
      exact hh (subset_tsupport _ hn)]
    simp
  exact integral_add h1 h2

theorem actual_finite_density_electronic_derivative (K : ℕ) (ψ : ∀ n, U × Sector n → E)
    (hs : ∀ n ≤ K, ContDiff ℝ 1 (ψ n)) (hc : ∀ n ≤ K, HasCompactSupport (ψ n))
    (X w : U) (y : PhysSpace) :
    fderiv ℝ (finiteDensityJoint K ψ) (X,y) (w,0) =
      2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*
        (sectorFieldDensity (fun z=>ψ n (X,z)) (jointPartial (ψ (n+1)) X w) y +
         sectorFieldDensity (jointPartial (ψ n) X w) (fun z=>ψ (n+1) (X,z)) y) := by
  let F (n : ℕ) : U × PhysSpace → ℝ := sectDensityJoint (ψ n) (ψ (n+1))
  have hF (n : ℕ) (hn : n∈Finset.range K) : ContDiff ℝ 1 (F n) :=
    (actual_sector_joint_density_C1 _ _ (hs _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))).1
  have hsum : ContDiff ℝ 1 (fun q : U × PhysSpace => ∑ n ∈ Finset.range K, Real.sqrt (n+1)*F n q) :=
    ContDiff.sum fun n hn => contDiff_const.mul (hF n hn)
  change fderiv ℝ (fun q : U × PhysSpace => 2*∑ n ∈ Finset.range K, Real.sqrt (n+1)*F n q) (X,y) (w,0) = _
  rw [fderiv_const_mul (hsum.differentiable le_rfl _),ContinuousLinearMap.smul_apply,smul_eq_mul]
  have he : (fun q : U × PhysSpace => ∑ n ∈ Finset.range K, Real.sqrt (n+1)*F n q) =
      ∑ n ∈ Finset.range K, (fun q : U × PhysSpace => Real.sqrt (n+1)*F n q) := by
    funext q
    simp
  rw [he,fderiv_sum (fun n hn => ((contDiff_const.mul (hF n hn)).differentiable le_rfl _)),
    ContinuousLinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [fderiv_const_mul ((hF n hn).differentiable le_rfl _),ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold F
  rw [actual_sector_density_electronic_derivative _ _ (hs _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hs _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (hc _ (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))]

end NeutralFrohlichFock
