import LiebActualPhysicalTubeShrinking

/-! Literal canonical scalar filler mass is the prescribed root mass
divided by the particle count. The actual shrinking spin cut and
constructed residual then give strong diagonal convergence of the sewn
state, conditional only on the old residual's small cost and the
original scaled projected tube mass estimate. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_scalar_density_mass (f : X→ℝ) (hf : MemLp f 2) :
    (∫ x,actualPhysicalScalarDensity f x)=((N+1:ℕ):ℝ)*(∫ x,(f x)^2) := by
  let e := actualPhysicalConsSplit N d
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hp := actual_physical_cons_split_measure N d
  have hI := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h := (hp.integrable_comp_emb e.measurableEmbedding).mpr hI
  have hE := hp.integral_comp e.measurableEmbedding (fun x=>(f x)^2)
  change Integrable (fun p : E×Y=>(f (e p))^2) _ at h
  change (∫ p : E×Y,(f (e p))^2 ∂((volume : Measure E).prod (volume : Measure Y)))=_ at hE
  simp_rw [he] at h hE
  unfold actualPhysicalScalarDensity
  rw [integral_const_mul,←integral_prod _ h,hE]

theorem actual_canonical_filler_mass_exact (A : ActualPhysicalRootApprox d) (ell : ℝ) (hℓ : 0<ell) :
    (∫ x,(actualCanonicalLatticeFiller N A ell hℓ x)^2)=(∫ x,(A.f x)^2)/((N+1:ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  have hm := actual_scalar_density_mass _ (h A ell hℓ).1
  rw [integral_congr_ae (h A ell hℓ).2.2.2.1] at hm
  apply (eq_div_iff (by positivity : ((N+1:ℕ):ℝ)≠0)).mpr
  linarith only [hm, mul_comm ((N+1:ℕ):ℝ) (∫ x,(actualCanonicalLatticeFiller N A ell hℓ x)^2)]

theorem actual_canonical_filler_small (A : ℕ→ActualPhysicalRootApprox d) (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n)
    (hMass : Tendsto (fun n=>∫ x,((A n).f x)^2) atTop (𝓝 0))
    (hScale : Tendsto (fun n=>(∫ x,((A n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hGrad : Tendsto (fun n=>∑ j,∫ x,((A n).df j x)^2) atTop (𝓝 0)) :
    (Tendsto (fun n=>∫ x,(actualCanonicalLatticeFiller N (A n) (ell n) (hℓ n) x)^2) atTop (𝓝 0)) ∧
      ∀ i : I,Tendsto (fun n=>∫ x,(actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n) i x)^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := actual_canonical_physical_lattice_filler_core (N:=N) (d:=d)
  constructor
  · simp_rw [actual_canonical_filler_mass_exact]
    simpa using hMass.div_const (((N+1:ℕ):ℝ))
  · intro i
    have hB n : (∫ x,(actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n) i x)^2)≤
        C*((∑ j,∫ x,((A n).df j x)^2)+(∫ x,((A n).f x)^2)/(ell n)^2) := by
      have h1 := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun j : I=>∫ x,(actualCanonicalLatticeFillerJet N (A n) (ell n) (hℓ n) j x)^2)
        (fun _ _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)
      apply h1.trans
      have he := (h (A n) (ell n) (hℓ n)).2.2.2.2.2.2
      simpa [div_eq_mul_inv,inv_pow,mul_comm] using he
    have hT : Tendsto (fun n=>C*((∑ j,∫ x,((A n).df j x)^2)+(∫ x,((A n).f x)^2)/(ell n)^2)) atTop (𝓝 0) := by
      simpa using (hGrad.add hScale).const_mul C
    exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hB hT

theorem actual_residual_small_from_tube
    (Ω : Set E) (hΩ : IsOpen Ω) (v : ℕ→X→V) (w : ℕ→I→X→V)
    (h : ∀ n,ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain N Ω) (v n) (w n))
    (ell : ℕ→ℝ) (hℓ : ∀ n,0<ell n) (hL : Tendsto ell atTop (𝓝 0))
    (W0 : ℕ→ActualPhysicalRootApprox d) (hW0 : ∀ n,ActualRootDirichletSupported Ω (W0 n))
    (hWmass : Tendsto (fun n=>(∫ x,((W0 n).f x)^2)/(ell n)^2) atTop (𝓝 0))
    (hWgrad : Tendsto (fun n=>∑ j,∫ x,((W0 n).df j x)^2) atTop (𝓝 0))
    (hBsc : Tendsto (fun n=>(∫ x,‖actualPhysicalSpinRemoved (ell n) (v n) x‖^2)/(ell n)^2) atTop (𝓝 0))
    (hDB : ∀ i : I,Tendsto (fun n=>∫ x,‖actualPhysicalSpinRemovedJet (ell n) (v n) (w n) i x‖^2) atTop (𝓝 0)) :
    ∃ A : ℕ→ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (A n)) ∧
      (∀ n,∀ᵐ x ∂volume,((A n).f x)^2=((W0 n).f x)^2+
        actualSpinPhysicalDensity (actualPhysicalSpinRemoved (ell n) (v n)) x) ∧
      Tendsto (fun n=>∫ x,((A n).f x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>(∫ x,((A n).f x)^2)/(ell n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∑ j,∫ x,((A n).df j x)^2) atTop (𝓝 0) := by
  choose A hA hAf hAm hAe using (fun n=>actual_physical_spin_tube_residual_root Ω hΩ (v n) (w n) (h n) (ell n) (hℓ n) (W0 n) (hW0 n))
  have hAS : Tendsto (fun n=>(∫ x,((A n).f x)^2)/(ell n)^2) atTop (𝓝 0) := by
    have h := hWmass.add (hBsc.const_mul (((N+1:ℕ):ℝ)))
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    rw [hAm n,add_div,mul_div_assoc]
  have hAM : Tendsto (fun n=>∫ x,((A n).f x)^2) atTop (𝓝 0) := by
    have h := hAS.mul (hL.pow 2)
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [] with n
    rw [div_mul_cancel₀ _ (sq_pos_of_pos (hℓ n)).ne']
  have hg := tendsto_finset_sum (Finset.univ : Finset (Fin (d+1))) (fun j _=>hDB (0,j))
  have hg' : Tendsto (fun n=>∑ j : Fin (d+1),∫ x,‖actualPhysicalSpinRemovedJet (ell n) (v n) (w n) (0,j) x‖^2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using hg
  have hUpper := hWgrad.add (hg'.const_mul (((N+1:ℕ):ℝ)))
  simp only [mul_zero,add_zero] at hUpper
  exact ⟨A,hA,hAf,hAM,hAS,squeeze_zero (fun _=>Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _) hAe hUpper⟩

#print axioms actual_scalar_density_mass
#print axioms actual_canonical_filler_mass_exact
#print axioms actual_canonical_filler_small
#print axioms actual_residual_small_from_tube
end LiebFiniteSpinSewing
