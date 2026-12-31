import BaurExplicitCounterexampleRelativeSpectrum

/-! Quantitative spectral-core approximation: linear combinations
of three smooth Fourier-core profiles have actual physical Gram
mass and magnetic energy. These identities reduce the remaining
min–max density link to approximation of three Gram matrices, rather
than assuming a strict below-threshold subspace already exists. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators ComplexConjugate Topology
namespace BaurAnnulus
variable {ι:Type*} [Fintype ι]

def actualDiskProfileCombination (a:Fin 3→ι→ℝ→ℂ) (c:Fin 3→ℂ):ι→ℝ→ℂ:=
  ∑ j,c j • a j

def actualDiskProfileMap (a:Fin 3→ι→ℝ→ℂ):(Fin 3→ℂ) →ₗ[ℂ] (ι→ℝ→ℂ) where
  toFun:=actualDiskProfileCombination a
  map_add' c d:=by
    simp only [actualDiskProfileCombination,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' q c:=by
    simp only [actualDiskProfileCombination,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,
      Finset.smul_sum]

theorem actual_disk_complex_core_add {v w:ℝ→ℂ} (hv:ActualDiskComplexCore v)
    (hw:ActualDiskComplexCore w):ActualDiskComplexCore (v+w):=
  ⟨hv.1.add hw.1,hv.2.1.add hw.2.1,fun x hx=>by simp [Pi.add_apply,hv.2.2 x hx,hw.2.2 x hx]⟩

theorem actual_disk_complex_core_const_smul (c:ℂ) {v:ℝ→ℂ} (hv:ActualDiskComplexCore v):
    ActualDiskComplexCore (c • v):=
  ⟨by simpa [smul_eq_mul,Pi.smul_apply] using (contDiff_const.mul hv.1 : ContDiff ℝ 2 (fun x=>c*v x)),
    hv.2.1.smul_left,fun x hx=>by simp [hv.2.2 x hx]⟩

theorem actual_disk_profile_combination_core (a:Fin 3→ι→ℝ→ℂ) (c:Fin 3→ℂ)
    (ha:∀ j i,ActualDiskComplexCore (a j i)) (i:ι):
    ActualDiskComplexCore (actualDiskProfileCombination a c i):=by
  have hEq:actualDiskProfileCombination a c i=
    (c 0 • a 0 i+c 1 • a 1 i)+c 2 • a 2 i:=by
    funext x
    simp [actualDiskProfileCombination,Fin.sum_univ_three]
  rw [hEq]
  exact actual_disk_complex_core_add
    (actual_disk_complex_core_add (actual_disk_complex_core_const_smul _ (ha 0 i))
      (actual_disk_complex_core_const_smul _ (ha 1 i))) (actual_disk_complex_core_const_smul _ (ha 2 i))

theorem actual_disk_mode_profile_combination (B:ℝ) (m:ℤ) (a:Fin 3→ℝ→ℂ)
    (c:Fin 3→ℂ) (z:ℂ):
    actualDiskPhysicalMode B m (fun x=>∑ j,c j*a j x) z=
      ∑ j,c j*actualDiskPhysicalMode B m (a j) z:=by
  simp_rw [actual_disk_mode_cartesian]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actual_disk_finite_profile_combination (B:ℝ) (label:ι→ℤ)
    (a:Fin 3→ι→ℝ→ℂ) (c:Fin 3→ℂ) (z:ℂ):
    actualDiskFiniteMode B label (actualDiskProfileCombination a c) z=
      ∑ j,c j*actualDiskFiniteMode B label (a j) z:=by
  unfold actualDiskFiniteMode
  have he(i:ι):actualDiskProfileCombination a c i=(fun x=>∑ j,c j*a j i x):=by
    funext x
    simp [actualDiskProfileCombination]
  simp_rw [he,actual_disk_mode_profile_combination]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem actual_disk_finite_mode_contDiff (B:ℝ) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)):ContDiff ℝ 2 (actualDiskFiniteMode B label v):=by
  unfold actualDiskFiniteMode
  exact ContDiff.sum (fun i _=>actual_disk_mode_contDiff B (label i) (v i) (hv i).1)

theorem actual_disk_finite_mode_memLp (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)):
    MemLp (actualDiskFiniteMode B label v) 2 (actualDiskMeasure B):=
  memLp_finset_sum _ (fun i _=>actual_disk_mode_memLp B hB (label i) (v i) (hv i))

theorem actual_disk_finite_magnetic_memLp (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)) (q:ℂ):
    MemLp (fun z=>actualMagneticDirectional B (actualDiskFiniteMode B label v) z q)
      2 (actualDiskMeasure B):=by
  simp_rw [actual_disk_finite_magnetic_linear B label v hv]
  exact memLp_finset_sum _ (fun i _=>actual_disk_magnetic_memLp B hB (label i) (v i) (hv i) q)

def actualDiskBasisMassGram (B:ℝ) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ) (i j:Fin 3):ℂ:=
  ∫ z,(starRingEnd ℂ) (actualDiskFiniteMode B label (a i) z)*actualDiskFiniteMode B label (a j) z
    ∂actualDiskMeasure B

def actualDiskBasisEnergyGram (B:ℝ) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ) (i j:Fin 3):ℂ:=
  ∫ z,actualMagneticCross B (actualDiskFiniteMode B label (a i)) (actualDiskFiniteMode B label (a j)) z
    ∂actualDiskMeasure B

def actualWeightedGram (c:Fin 3→ℂ) (M:Fin 3→Fin 3→ℂ):ℂ:=
  ∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*M i j

theorem actual_disk_basis_mass_gram (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (a:Fin 3→ι→ℝ→ℂ) (ha:∀ j i,ActualDiskComplexCore (a j i)) (c:Fin 3→ℂ):
    (actualDiskFiniteMass B label (actualDiskProfileCombination a c):ℂ)=
      actualWeightedGram c (actualDiskBasisMassGram B label a):=by
  let f(i:Fin 3):ℂ→ℂ:=actualDiskFiniteMode B label (a i)
  have h:=actual_integral_weighted_cross_sum c f (fun i=>actual_disk_finite_mode_memLp B hB label (a i) (ha i))
  simp_rw [Complex.conj_mul',←Complex.ofReal_pow] at h
  rw [_root_.integral_complex_ofReal] at h
  unfold actualDiskFiniteMass actualWeightedGram actualDiskBasisMassGram
  simp_rw [actual_disk_finite_profile_combination]
  exact h

theorem actual_disk_basis_magnetic_linear (B:ℝ) (label:ι→ℤ)
    (a:Fin 3→ι→ℝ→ℂ) (ha:∀ j i,ActualDiskComplexCore (a j i)) (c:Fin 3→ℂ)
    (z q:ℂ):
    actualMagneticDirectional B (actualDiskFiniteMode B label (actualDiskProfileCombination a c)) z q=
      ∑ j,c j*actualMagneticDirectional B (actualDiskFiniteMode B label (a j)) z q:=by
  let f(i:Fin 3):ℂ→ℂ:=actualDiskFiniteMode B label (a i)
  have hf(i:Fin 3):DifferentiableAt ℝ (f i) z:=
    (actual_disk_finite_mode_contDiff B label (a i) (ha i)).differentiable (by norm_num) z
  have he:actualDiskFiniteMode B label (actualDiskProfileCombination a c)=
      (fun w=>∑ j,c j*f j w):=funext (actual_disk_finite_profile_combination B label a c)
  rw [he]
  have hder:fderiv ℝ (fun w=>∑ i,c i*f i w) z=
      ∑ i,c i • fderiv ℝ (f i) z:=by
    rw [fderiv_fun_sum (fun i _=> (hf i).const_mul (c i))]
    simp_rw [fderiv_const_mul (hf _)]
  unfold actualMagneticDirectional
  rw [hder,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_disk_basis_energy_gram (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (a:Fin 3→ι→ℝ→ℂ) (ha:∀ j i,ActualDiskComplexCore (a j i)) (c:Fin 3→ℂ):
    (actualDiskFiniteEnergy B label (actualDiskProfileCombination a c):ℂ)=
      actualWeightedGram c (actualDiskBasisEnergyGram B label a):=by
  let μ:=actualDiskMeasure B
  let f(i:Fin 3)(z:ℂ):ℂ:=actualMagneticDirectional B (actualDiskFiniteMode B label (a i)) z 1
  let g(i:Fin 3)(z:ℂ):ℂ:=actualMagneticDirectional B (actualDiskFiniteMode B label (a i)) z Complex.I
  have hf:∀ i,MemLp (f i) 2 μ:=fun i=>actual_disk_finite_magnetic_memLp B hB label (a i) (ha i) 1
  have hg:∀ i,MemLp (g i) 2 μ:=fun i=>actual_disk_finite_magnetic_memLp B hB label (a i) (ha i) Complex.I
  have hF:MemLp (fun z=>∑ i,c i*f i z) 2 μ:=memLp_finset_sum _ (fun i _=>(hf i).const_mul _)
  have hG:MemLp (fun z=>∑ i,c i*g i z) 2 μ:=memLp_finset_sum _ (fun i _=>(hg i).const_mul _)
  have hEq:(fun z=>actualMagneticCross B (actualDiskFiniteMode B label (actualDiskProfileCombination a c))
      (actualDiskFiniteMode B label (actualDiskProfileCombination a c)) z)=
    (fun z=>(starRingEnd ℂ) (∑ i,c i*f i z)*(∑ j,c j*f j z)+
      (starRingEnd ℂ) (∑ i,c i*g i z)*(∑ j,c j*g j z)):=by
    funext z
    unfold actualMagneticCross
    rw [actual_disk_basis_magnetic_linear B label a ha c z 1,
      actual_disk_basis_magnetic_linear B label a ha c z Complex.I]
  have hI:(∫ z,actualMagneticCross B (actualDiskFiniteMode B label (actualDiskProfileCombination a c))
      (actualDiskFiniteMode B label (actualDiskProfileCombination a c)) z ∂μ)=
    actualWeightedGram c (actualDiskBasisEnergyGram B label a):=by
    rw [hEq,integral_add (actual_complex_cross_integrable hF hF) (actual_complex_cross_integrable hG hG),
      actual_integral_weighted_cross_sum c f hf,actual_integral_weighted_cross_sum c g hg,
      ←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←mul_add,←integral_add
      (actual_complex_cross_integrable (hf _) (hf _)) (actual_complex_cross_integrable (hg _) (hg _))]
    rfl
  simp_rw [actual_magnetic_self] at hI
  rw [_root_.integral_complex_ofReal] at hI
  exact hI

#print axioms BaurAnnulus.actual_disk_complex_core_add
#print axioms BaurAnnulus.actual_disk_complex_core_const_smul
#print axioms BaurAnnulus.actual_disk_profile_combination_core
#print axioms BaurAnnulus.actual_disk_mode_profile_combination
#print axioms BaurAnnulus.actual_disk_finite_profile_combination
#print axioms BaurAnnulus.actual_disk_finite_mode_contDiff
#print axioms BaurAnnulus.actual_disk_finite_mode_memLp
#print axioms BaurAnnulus.actual_disk_finite_magnetic_memLp
#print axioms BaurAnnulus.actual_disk_basis_mass_gram
#print axioms BaurAnnulus.actual_disk_basis_magnetic_linear
#print axioms BaurAnnulus.actual_disk_basis_energy_gram
end BaurAnnulus
