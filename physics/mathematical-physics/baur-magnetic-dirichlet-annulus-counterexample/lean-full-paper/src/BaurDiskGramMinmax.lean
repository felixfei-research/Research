import BaurDiskBasisApproximation

/-! The finite-dimensional min–max step follows from ordinary approximation
of three orthonormal eigendata Gram matrices in the smooth Fourier core.
The perturbation argument uses actual Cartesian mass and magnetic forms.
No strict Rayleigh subspace is assumed here. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators ComplexConjugate
namespace BaurAnnulus

def actualCoefficientNormSq (c:Fin 3→ℂ):ℝ:=∑ i,‖c i‖^2

theorem actual_coefficient_norm_sq_nonneg (c:Fin 3→ℂ):0≤actualCoefficientNormSq c:=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem actual_coefficient_product_bound (c:Fin 3→ℂ) (i j:Fin 3):
    ‖c i‖*‖c j‖≤actualCoefficientNormSq c:=by
  have hi:‖c i‖^2≤actualCoefficientNormSq c:=
    Finset.single_le_sum (fun k _=>sq_nonneg ‖c k‖) (Finset.mem_univ i)
  have hj:‖c j‖^2≤actualCoefficientNormSq c:=
    Finset.single_le_sum (fun k _=>sq_nonneg ‖c k‖) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖c i‖-‖c j‖)]

theorem actual_coefficient_norm_sq_pos (c:Fin 3→ℂ) (hc:c≠0):0<actualCoefficientNormSq c:=by
  obtain ⟨i,hi⟩:∃ i,c i≠0:=by
    by_contra! h
    exact hc (funext h)
  have hle:=actual_coefficient_product_bound c i i
  have hp:=norm_pos_iff.mpr hi
  nlinarith [mul_pos hp hp]

theorem actual_weighted_gram_perturbation (c:Fin 3→ℂ) (M M0:Fin 3→Fin 3→ℂ)
    (ε:ℝ) (hε:0≤ε) (h:∀ i j,‖M i j-M0 i j‖≤ε):
    ‖actualWeightedGram c M-actualWeightedGram c M0‖≤9*ε*actualCoefficientNormSq c:=by
  unfold actualWeightedGram
  simp_rw [←Finset.sum_sub_distrib,←mul_sub]
  calc
    _ ≤ ∑ i,‖∑ j,((starRingEnd ℂ) (c i)*c j)*(M i j-M0 i j)‖:=norm_sum_le _ _
    _ ≤ ∑ i,∑ j,‖((starRingEnd ℂ) (c i)*c j)*(M i j-M0 i j)‖:=
      Finset.sum_le_sum (fun i _=>norm_sum_le _ _)
    _ ≤ ∑ i:Fin 3,∑ j:Fin 3, ε*actualCoefficientNormSq c:=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul,Complex.norm_conj]
      calc
        _ ≤ (‖c i‖*‖c j‖)*ε:=mul_le_mul_of_nonneg_left (h i j) (by positivity)
        _ ≤ actualCoefficientNormSq c*ε:=mul_le_mul_of_nonneg_right (actual_coefficient_product_bound c i j) hε
        _ = _:=mul_comm _ _
    _ = _:=by simp; ring

def actualDiagonalGram (lam:Fin 3→ℝ) (i j:Fin 3):ℂ:=if i=j then (lam i:ℂ) else 0

theorem actual_weighted_gram_diagonal (c:Fin 3→ℂ) (lam:Fin 3→ℝ):
    actualWeightedGram c (actualDiagonalGram lam)=((∑ i,‖c i‖^2*lam i:ℝ):ℂ):=
  actual_weighted_diagonal_sum c lam

theorem actual_disk_gram_mass_energy_bounds {ι:Type*} [Fintype ι]
    (B:ℝ) (hB:0<B) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ)
    (ha:∀ j i,ActualDiskComplexCore (a j i)) (lam:Fin 3→ℝ) (ell ε:ℝ)
    (hε:0≤ε) (hlam:∀ i,lam i≤ell)
    (hM:∀ i j,‖actualDiskBasisMassGram B label a i j-actualDiagonalGram (fun _=>1) i j‖≤ε)
    (hE:∀ i j,‖actualDiskBasisEnergyGram B label a i j-actualDiagonalGram lam i j‖≤ε)
    (c:Fin 3→ℂ):
    (1-9*ε)*actualCoefficientNormSq c≤actualDiskFiniteMass B label (actualDiskProfileCombination a c) ∧
    actualDiskFiniteEnergy B label (actualDiskProfileCombination a c)≤(ell+9*ε)*actualCoefficientNormSq c:=by
  have hm:=actual_weighted_gram_perturbation c _ _ ε hε hM
  have he:=actual_weighted_gram_perturbation c _ _ ε hε hE
  rw [←actual_disk_basis_mass_gram B hB label a ha c,actual_weighted_gram_diagonal] at hm
  simp only [mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hm
  change |actualDiskFiniteMass B label (actualDiskProfileCombination a c)-actualCoefficientNormSq c|≤_ at hm
  rw [←actual_disk_basis_energy_gram B hB label a ha c,actual_weighted_gram_diagonal] at he
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  have hlamsum:(∑ i,‖c i‖^2*lam i)≤ell*actualCoefficientNormSq c:=by
    rw [actualCoefficientNormSq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm ell]
    exact mul_le_mul_of_nonneg_left (hlam i) (sq_nonneg _)
  constructor
  · have hm' := (abs_le.mp hm).1
    linarith
  · have he' := (abs_le.mp he).2
    linarith

/-- Ordinary spectral approximation data. Orthonormal eigenfunctions in
the form domain admit smooth finite Fourier approximants in both mass
and form Gram entries. This excludes any pre-assumed three-dimensional
strict Rayleigh subspace. -/
def ActualDiskSpectralGramApprox (B ell:ℝ):Prop:=
  0≤ell ∧ ∀ ε:ℝ,0<ε→∃ N:ℕ,∃ label:Fin N→ℤ,∃ a:Fin 3→Fin N→ℝ→ℂ,∃ lam:Fin 3→ℝ,
    Function.Injective label ∧ (∀ j i,ActualDiskComplexCore (a j i)) ∧ (∀ i,lam i≤ell) ∧
    (∀ i j,‖actualDiskBasisMassGram B label a i j-actualDiagonalGram (fun _=>1) i j‖≤ε) ∧
    (∀ i j,‖actualDiskBasisEnergyGram B label a i j-actualDiagonalGram lam i j‖≤ε)

theorem actual_disk_spectral_bridge_of_gram_approx (B:ℝ) (hB:0<B) (ell:ℝ)
    (hA:ActualDiskSpectralGramApprox B ell):ActualDiskSpectralCoreBridge B ell:=by
  intro γ hγ
  have hγp:0<γ:=hA.1.trans_lt hγ
  let ε:=min (1/18:ℝ) ((γ-ell)/(18*(γ+1)))
  have hε:0<ε:=lt_min (by norm_num) (div_pos (sub_pos.mpr hγ) (by positivity))
  have hε1:ε≤1/18:=min_le_left _ _
  have hε2:ε≤(γ-ell)/(18*(γ+1)):=min_le_right _ _
  have hε3:ε*(18*(γ+1))≤γ-ell:=(le_div_iff₀ (by positivity)).mp hε2
  have hmass:0<1-9*ε:=by linarith
  have hstrict:ell+9*ε<γ*(1-9*ε):=by nlinarith
  obtain ⟨N,label,a,lam,hl,ha,hlam,hM,hE⟩:=hA.2 ε hε
  let T:=actualDiskProfileMap a
  have hpos(c:Fin 3→ℂ)(hc:c≠0):0<actualDiskFiniteMass B label (T c):=
    (mul_pos hmass (actual_coefficient_norm_sq_pos c hc)).trans_le
      (actual_disk_gram_mass_energy_bounds B hB label a ha lam ell ε hε.le hlam hM hE c).1
  have hi:Function.Injective T:=by
    apply (injective_iff_map_eq_zero T).mpr
    intro c hc
    by_contra hn
    have hz:=hpos c hn
    rw [hc] at hz
    simp [actualDiskFiniteMass,actualDiskFiniteMode,actual_disk_mode_cartesian] at hz
  refine ⟨N,label,LinearMap.range T,hl,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    simp
  · rintro v ⟨c,rfl⟩ i
    exact actual_disk_profile_combination_core a c ha i
  · rintro v ⟨c,rfl⟩ hv
    have hc:c≠0:=fun h=>hv (h ▸ T.map_zero)
    have hb:=actual_disk_gram_mass_energy_bounds B hB label a ha lam ell ε hε.le hlam hM hE c
    change actualDiskFiniteEnergy B label (actualDiskProfileCombination a c)<
      γ*actualDiskFiniteMass B label (actualDiskProfileCombination a c)
    calc
      _ ≤ (ell+9*ε)*actualCoefficientNormSq c:=hb.2
      _ < (γ*(1-9*ε))*actualCoefficientNormSq c:=mul_lt_mul_of_pos_right hstrict (actual_coefficient_norm_sq_pos c hc)
      _ = γ*((1-9*ε)*actualCoefficientNormSq c):=mul_assoc _ _ _
      _ ≤ _:=mul_le_mul_of_nonneg_left hb.1 hγp.le

theorem actual_disk_spectral_lower_of_gram_approx (B:ℝ) (hB:0<B) (ell:ℝ)
    (hA:ActualDiskSpectralGramApprox B ell):3*B≤ell:=
  actual_disk_spectral_lower B hB ell (actual_disk_spectral_bridge_of_gram_approx B hB ell hA)

theorem actual_explicit_baur_counterexample_relative_gram_approx (ellAnn ellDisk:ℝ)
    (hAnn:∀ γ:ℝ,ActualDirichletTrialUpper (6*Real.pi) γ→ellAnn≤γ)
    (hDisk:ActualDiskSpectralGramApprox (6*Real.pi) ellDisk):
    (volume:Measure ℂ).real (actualExplicitAnnulus (6*Real.pi))=1 ∧
    (volume:Measure ℂ).real (actualDiskDomain (6*Real.pi))=1 ∧ ellAnn<ellDisk:=
  actual_explicit_baur_counterexample_relative_spectrum ellAnn ellDisk hAnn
    (actual_disk_spectral_bridge_of_gram_approx _ (by positivity) _ hDisk)

#print axioms BaurAnnulus.actual_coefficient_norm_sq_nonneg
#print axioms BaurAnnulus.actual_coefficient_product_bound
#print axioms BaurAnnulus.actual_coefficient_norm_sq_pos
#print axioms BaurAnnulus.actual_weighted_gram_perturbation
#print axioms BaurAnnulus.actual_weighted_gram_diagonal
#print axioms BaurAnnulus.actual_disk_gram_mass_energy_bounds
#print axioms BaurAnnulus.actual_disk_spectral_bridge_of_gram_approx
#print axioms BaurAnnulus.actual_disk_spectral_lower_of_gram_approx
#print axioms BaurAnnulus.actual_explicit_baur_counterexample_relative_gram_approx
end BaurAnnulus
