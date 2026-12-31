import BaurActualPlaneFormDomain

/-! The exact three-dimensional complex trial span in the actual
annular L² space. The mass and Cartesian magnetic form are diagonal
on this span, with every nonzero combination strictly below 3B.
Weak Dirichlet membership and spectral min–max remain separate. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate ENNReal BigOperators
namespace BaurAnnulus

def actualThreeMode (B:ℝ) (c:Fin 3→ℂ) (z:ℂ):ℂ:=
  ∑ m, c m * actualExplicitPlaneMode B m z

def actualModeMass (B:ℝ) (m:Fin 3):ℝ:=
  ∫ z, ‖actualExplicitPlaneMode B m z‖^2 ∂actualExplicitMeasure B

def actualModeEnergy (B:ℝ) (m:Fin 3):ℝ:=
  ∫ z, actualMagneticEnergyDensity B (actualExplicitPlaneMode B m) z ∂actualExplicitMeasure B

theorem actual_mode_mass_pos (B:ℝ) (hB:0<B) (m:Fin 3):0<actualModeMass B m:=
  (actual_explicit_plane_strict B hB m).1

theorem actual_mode_energy_lt (B:ℝ) (hB:0<B) (m:Fin 3):
    actualModeEnergy B m<3*B*actualModeMass B m:=
  (actual_explicit_plane_strict B hB m).2

theorem actual_mode_mass_cross_diagonal (B:ℝ) (hB:0<B) (m n:Fin 3):
    (∫ z,(starRingEnd ℂ) (actualExplicitPlaneMode B m z)*actualExplicitPlaneMode B n z
      ∂actualExplicitMeasure B)=(if m=n then (actualModeMass B m:ℂ) else 0):=by
  by_cases h:m=n
  · subst n
    simp only [if_true,Complex.conj_mul']
    simp_rw [←Complex.ofReal_pow]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    have hmn:(m:ℤ)≠(n:ℤ):=by exact_mod_cast (Fin.val_ne_of_ne h)
    exact actual_plane_orthogonal (actualRadius B a) (actualRadius B b)
      (actual_radius_positive B a hB a_pos).le (m:ℤ) (n:ℤ) hmn
      (fun r=>(actualExplicitU B m r:ℂ)) (fun r=>(actualExplicitU B n r:ℂ))

theorem actual_mode_magnetic_cross_diagonal (B:ℝ) (hB:0<B) (m n:Fin 3):
    (∫ z,actualMagneticCross B (actualExplicitPlaneMode B m) (actualExplicitPlaneMode B n) z
      ∂actualExplicitMeasure B)=(if m=n then (actualModeEnergy B m:ℂ) else 0):=by
  by_cases h:m=n
  · subst n
    simp only [if_true,actual_magnetic_self]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    exact actual_explicit_plane_magnetic_orthogonality B hB m n (Fin.val_ne_of_ne h)

theorem actual_cross_scalar_sum_pointwise {ι:Type*} [Fintype ι] (c f:ι→ℂ):
    (starRingEnd ℂ) (∑ i,c i*f i)*(∑ j,c j*f j)=
      ∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*((starRingEnd ℂ) (f i)*f j):=by
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  ring

theorem actual_integral_weighted_cross_sum {ι:Type*} [Fintype ι] {μ:Measure ℂ}
    (c:ι→ℂ) (f:ι→ℂ→ℂ) (hf:∀ i,MemLp (f i) 2 μ):
    (∫ z,(starRingEnd ℂ) (∑ i,c i*f i z)*(∑ j,c j*f j z) ∂μ)=
      ∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*
        (∫ z,(starRingEnd ℂ) (f i z)*f j z ∂μ):=by
  simp_rw [actual_cross_scalar_sum_pointwise c]
  have hI(i j:ι):Integrable (fun z=>((starRingEnd ℂ) (c i)*c j)*
      ((starRingEnd ℂ) (f i z)*f j z)) μ:=
    (actual_complex_cross_integrable (hf i) (hf j)).const_mul _
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _=>hI i j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact integral_const_mul _ _

theorem actual_weighted_diagonal_sum {ι:Type*} [Fintype ι] [DecidableEq ι]
    (c:ι→ℂ) (N:ι→ℝ):
    (∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*(if i=j then (N i:ℂ) else 0))=
      ((∑ i,‖c i‖^2*N i:ℝ):ℂ):=by
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Complex.conj_mul']
  · intro j hj hn
    simp [if_neg (Ne.symm hn)]
  · simp

theorem actual_three_mode_mass_diagonal (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    (∫ z,‖actualThreeMode B c z‖^2 ∂actualExplicitMeasure B)=
      ∑ i,‖c i‖^2*actualModeMass B i:=by
  have h:=actual_integral_weighted_cross_sum c (fun i=>actualExplicitPlaneMode B i)
    (fun i=>actual_explicit_mode_memLp B hB i)
  simp_rw [actual_mode_mass_cross_diagonal B hB] at h
  rw [actual_weighted_diagonal_sum] at h
  simp_rw [Complex.conj_mul',←Complex.ofReal_pow] at h
  change (∫ z,((‖actualThreeMode B c z‖^2:ℝ):ℂ) ∂actualExplicitMeasure B)=_ at h
  rw [_root_.integral_complex_ofReal] at h
  exact_mod_cast h

theorem actual_magnetic_three_mode_linear (B:ℝ) (c:Fin 3→ℂ) (z v:ℂ)
    (hd:∀ m:ℕ,DifferentiableAt ℝ (actualExplicitPlaneMode B m) z):
    actualMagneticDirectional B (actualThreeMode B c) z v=
      ∑ m,c m*actualMagneticDirectional B (actualExplicitPlaneMode B m) z v:=by
  have hder:fderiv ℝ (actualThreeMode B c) z=
      ∑ i:Fin 3,c i • fderiv ℝ (actualExplicitPlaneMode B i) z:=by
    unfold actualThreeMode
    rw [fderiv_fun_sum (fun (i:Fin 3) _=> (hd (i:ℕ)).const_mul (c i))]
    have hi(i:Fin 3):fderiv ℝ (fun z=>c i*actualExplicitPlaneMode B i z) z=
        c i • fderiv ℝ (actualExplicitPlaneMode B i) z:=fderiv_const_mul (hd (i:ℕ)) (c i)
    simp_rw [hi]
  unfold actualMagneticDirectional
  rw [hder,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,actualThreeMode,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem actual_three_mode_energy_diagonal (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    (∫ z,actualMagneticEnergyDensity B (actualThreeMode B c) z ∂actualExplicitMeasure B)=
      ∑ i,‖c i‖^2*actualModeEnergy B i:=by
  let μ:=actualExplicitMeasure B
  let f(i:Fin 3)(z:ℂ):ℂ:=actualMagneticDirectional B (actualExplicitPlaneMode B i) z 1
  let g(i:Fin 3)(z:ℂ):ℂ:=actualMagneticDirectional B (actualExplicitPlaneMode B i) z Complex.I
  have hf:∀ i,MemLp (f i) 2 μ:=fun i=>(actual_explicit_magnetic_memLp B hB i).1
  have hg:∀ i,MemLp (g i) 2 μ:=fun i=>(actual_explicit_magnetic_memLp B hB i).2
  have hF:MemLp (fun z=>∑ i,c i*f i z) 2 μ:=by
    exact memLp_finset_sum _ (fun i _=>(hf i).const_mul _)
  have hG:MemLp (fun z=>∑ i,c i*g i z) 2 μ:=by
    exact memLp_finset_sum _ (fun i _=>(hg i).const_mul _)
  have hI1:=actual_complex_cross_integrable hF hF
  have hI2:=actual_complex_cross_integrable hG hG
  have hEq:(fun z=>actualMagneticCross B (actualThreeMode B c) (actualThreeMode B c) z)=ᵐ[μ]
      (fun z=>(starRingEnd ℂ) (∑ i,c i*f i z)*(∑ j,c j*f j z)+
        (starRingEnd ℂ) (∑ i,c i*g i z)*(∑ j,c j*g j z)):=by
    filter_upwards [actual_explicit_modes_differentiable_ae B hB] with z hz
    unfold actualMagneticCross
    rw [actual_magnetic_three_mode_linear B c z 1 hz,actual_magnetic_three_mode_linear B c z Complex.I hz]
  have hs:(∫ z,actualMagneticCross B (actualThreeMode B c) (actualThreeMode B c) z ∂μ)=
      ((∑ i,‖c i‖^2*actualModeEnergy B i:ℝ):ℂ):=by
    rw [integral_congr_ae hEq,integral_add hI1 hI2,
        actual_integral_weighted_cross_sum c f hf,actual_integral_weighted_cross_sum c g hg]
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←mul_add,←integral_add
      (actual_complex_cross_integrable (hf _) (hf _))
      (actual_complex_cross_integrable (hg _) (hg _))]
    change (∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*
      (∫ z,actualMagneticCross B (actualExplicitPlaneMode B i) (actualExplicitPlaneMode B j) z ∂μ))=_
    rw [←actual_weighted_diagonal_sum c (actualModeEnergy B)]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [show μ=actualExplicitMeasure B from rfl,actual_mode_magnetic_cross_diagonal B hB i j]
  simp_rw [actual_magnetic_self] at hs
  rw [_root_.integral_complex_ofReal] at hs
  exact_mod_cast hs

theorem actual_three_mode_nonzero_mass (B:ℝ) (hB:0<B) (c:Fin 3→ℂ) (hc:c≠0):
    0<∫ z,‖actualThreeMode B c z‖^2 ∂actualExplicitMeasure B:=by
  rw [actual_three_mode_mass_diagonal B hB]
  have hne:∃ i,c i≠0:=by
    by_contra! hh
    exact hc (funext hh)
  obtain ⟨i,hi⟩:=hne
  have hpos:0<‖c i‖^2*actualModeMass B i:=
    mul_pos (pow_pos (norm_pos_iff.mpr hi) 2) (actual_mode_mass_pos B hB i)
  exact hpos.trans_le (Finset.single_le_sum
    (fun j _=>mul_nonneg (sq_nonneg ‖c j‖) (actual_mode_mass_pos B hB j).le) (Finset.mem_univ i))

theorem actual_three_mode_rayleigh_strict (B:ℝ) (hB:0<B) (c:Fin 3→ℂ) (hc:c≠0):
    (∫ z,actualMagneticEnergyDensity B (actualThreeMode B c) z ∂actualExplicitMeasure B)
      <3*B*(∫ z,‖actualThreeMode B c z‖^2 ∂actualExplicitMeasure B):=by
  rw [actual_three_mode_energy_diagonal B hB,actual_three_mode_mass_diagonal B hB,Finset.mul_sum]
  have hne:∃ i,c i≠0:=by
    by_contra! hh
    exact hc (funext hh)
  obtain ⟨i,hi⟩:=hne
  apply Finset.sum_lt_sum
  · intro j hj
    calc
      _≤‖c j‖^2*(3*B*actualModeMass B j):=
        mul_le_mul_of_nonneg_left (actual_mode_energy_lt B hB j).le (sq_nonneg _)
      _=_:=by ring
  · exact ⟨i,Finset.mem_univ i,by
      calc
        _<‖c i‖^2*(3*B*actualModeMass B i):=
          mul_lt_mul_of_pos_left (actual_mode_energy_lt B hB i) (pow_pos (norm_pos_iff.mpr hi) 2)
        _=_:=by ring⟩

#print axioms BaurAnnulus.actual_mode_mass_pos
#print axioms BaurAnnulus.actual_mode_energy_lt
#print axioms BaurAnnulus.actual_mode_mass_cross_diagonal
#print axioms BaurAnnulus.actual_mode_magnetic_cross_diagonal
#print axioms BaurAnnulus.actual_cross_scalar_sum_pointwise
#print axioms BaurAnnulus.actual_integral_weighted_cross_sum
#print axioms BaurAnnulus.actual_weighted_diagonal_sum
#print axioms BaurAnnulus.actual_three_mode_mass_diagonal
#print axioms BaurAnnulus.actual_magnetic_three_mode_linear
#print axioms BaurAnnulus.actual_three_mode_energy_diagonal
#print axioms BaurAnnulus.actual_three_mode_nonzero_mass
#print axioms BaurAnnulus.actual_three_mode_rayleigh_strict
end BaurAnnulus
