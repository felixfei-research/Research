import TFIMCollectiveMinMax
import TFIMCollectiveParity

namespace SignedTFIM
open scoped BigOperators Matrix Topology
open Filter

theorem quadratic_mul_real {S : Type*} [Fintype S] (H : Matrix S S ℝ) (u : S → ℝ) (a : ℝ) :
    quadratic H (fun s => a*u s) = a^2*quadratic H u := by
  unfold quadratic
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem weighted_two_probe_minmax
    {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (i : S)
    (u v : S → ℝ) (d e : ℝ) (hd : 0<d) (he : 0<e)
    (hu : ∑ s, (u s)^2=d) (hv : ∑ s, (v s)^2=e)
    (huv : ∑ s, u s*v s=0)
    (hQ : u ⬝ᵥ (H *ᵥ v)+v ⬝ᵥ (H *ᵥ u)=0)
    (c : ℝ) (hU : quadratic H u ≤ c*d) (hV : quadratic H v ≤ c*e) :
      ∃ j ≠ i, hH.eigenvalues j ≤ c := by
  let a := (Real.sqrt d)⁻¹
  let b := (Real.sqrt e)⁻¹
  have ha : a^2*d=1 := by unfold a; rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have hb : b^2*e=1 := by unfold b; rw [inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']
  refine realMatrix_exists_other_eigenvalue_le_of_two_probes H hH i (fun s => a*u s) (fun s => b*v s)
    ?_ ?_ ?_ ?_ c ?_ ?_
  · simpa only [mul_pow,← Finset.mul_sum,hu] using ha
  · simpa only [mul_pow,← Finset.mul_sum,hv] using hb
  · have hh : (∑ s, (a*u s)*(b*v s)) = a*b*(∑ s, u s*v s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm ..)
    rw [hh,huv,mul_zero]
  · have hbil (x y : S → ℝ) (p q : ℝ) :
        (fun s => p*x s) ⬝ᵥ (H *ᵥ (fun s => q*y s)) = p*q*(x ⬝ᵥ (H *ᵥ y)) := by
      simp only [dotProduct,Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hbil,hbil,mul_comm b a,← mul_add,hQ,mul_zero]
  · rw [quadratic_mul_real]
    exact (mul_le_mul_of_nonneg_left hU (sq_nonneg a)).trans_eq
      (by
        calc
          _ = c*(a^2*d) := by ring
          _ = c := by rw [ha,mul_one])
  · rw [quadratic_mul_real]
    exact (mul_le_mul_of_nonneg_left hV (sq_nonneg b)).trans_eq
      (by
        calc
          _ = c*(b^2*e) := by ring
          _ = c := by rw [hb,mul_one])

#print axioms weighted_two_probe_minmax


theorem collectiveQuadratic_mono_decreasing {N : ℕ} (hN : 0<N) (η w W : ℝ) (hw : w≤W)
    (z : (Fin N → Bool) → ℝ) :
    quadratic (tfimMatrix (collectiveInteraction (Fin N) W) (fun _ => 0) (fun _ => η)) z ≤
      quadratic (tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)) z := by
  have hU := collectiveRelativeEnergy_eq_actual η w z
  have hV := collectiveRelativeEnergy_eq_actual η W z
  rw [Fintype.card_fin,collectiveRelativeEnergy] at hU hV
  rw [Fintype.card_fin] at hU hV
  have hDot : 0 ≤ collectiveDot (collectSites pauliZReal z) (collectSites pauliZReal z) := by
    unfold collectiveDot
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : w/(2*(N:ℝ)) ≤ W/(2*(N:ℝ)) := div_le_div_of_nonneg_right hw (by positivity)
  linarith [mul_le_mul_of_nonneg_right hd hDot]
#print axioms collectiveQuadratic_mono_decreasing
/-- The even and odd oscillator probes give an asymptotic bound on the second
    energy of the actual finite Pauli Hamiltonian, without a sector restriction. -/
theorem collectiveParity_two_probe_bound_mono (η w Wc c : ℝ) (hwW : w ≤ Wc) (M : ℕ) (u v : ℕ → ℝ)
    (hu : 0 < truncatedParityNormSq u M) (hv : 0 < truncatedParityNormSq v M)
    (hU : oscillatorTrialEnergy η w (2*M+1) (parityWave false u) < c*truncatedParityNormSq u M)
    (hV : oscillatorTrialEnergy η w (2*M+1) (parityWave true v) < c*truncatedParityNormSq v M) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) Wc) (fun _ => 0) (fun _ => η)
      ∀ i, ∃ j ≠ i, hH.eigenvalues j + η*(N:ℝ) ≤ c := by
  let K := 2*M+1
  let f := parityWave false u
  let g := parityWave true v
  have hF := (collective_spinDickeTrial_energy_tendsto η w K f).eventually_lt_const hU
  have hG := (collective_spinDickeTrial_energy_tendsto η w K g).eventually_lt_const hV
  filter_upwards [eventually_ge_atTop (K+1),hF,hG] with N hN hFN hGN
  haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let H := tfimMatrix (collectiveInteraction (Fin N) Wc) (fun _ => 0) (fun _ => η)
  let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) Wc) (fun _ => 0) (fun _ => η)
  let V := spinWalshTransform (spinDickeTrial N f K)
  let W := spinWalshTransform (spinDickeTrial N g K)
  have huN : ∑ s, (V s)^2 = truncatedParityNormSq u M := by
    simp_rw [pow_two]
    change collectiveDot V V = _
    unfold V
    rw [spinWalshTransform_isometry,spinDickeTrial_norm N K (by omega)]
    exact parityWave_norm false u M
  have hvN : ∑ s, (W s)^2 = truncatedParityNormSq v M := by
    simp_rw [pow_two]
    change collectiveDot W W = _
    unfold W
    rw [spinWalshTransform_isometry,spinDickeTrial_norm N K (by omega)]
    exact parityWave_norm true v M
  obtain ⟨hVW,hMix⟩ := spinWalshDickeTrial_parities N K hN η Wc u v
  have hU' : quadratic H V ≤ (c-η*(N:ℝ))*truncatedParityNormSq u M := by
    apply (collectiveQuadratic_mono_decreasing (N:=N) (by omega) η w Wc hwW V).trans
    change quadratic (tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)) V + η*(N:ℝ)*(∑ k ∈ Finset.range (2*M+1+1), (parityWave false u k)^2) <
       c*truncatedParityNormSq u M at hFN
    rw [parityWave_norm] at hFN
    nlinarith [hFN.le]
  have hV' : quadratic H W ≤ (c-η*(N:ℝ))*truncatedParityNormSq v M := by
    apply (collectiveQuadratic_mono_decreasing (N:=N) (by omega) η w Wc hwW W).trans
    change quadratic (tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)) W + η*(N:ℝ)*(∑ k ∈ Finset.range (2*M+1+1), (parityWave true v k)^2) <
       c*truncatedParityNormSq v M at hGN
    rw [parityWave_norm] at hGN
    nlinarith [hGN.le]
  dsimp only
  intro i
  obtain ⟨j,hji,hj⟩ := weighted_two_probe_minmax H hH i V W _ _ hu hv huN hvN
    hVW hMix (c-η*(N:ℝ)) hU' hV'
  exact ⟨j,hji,by linarith⟩


theorem collectiveParity_two_probe_bound (η w c : ℝ) (M : ℕ) (u v : ℕ → ℝ)
    (hu : 0 < truncatedParityNormSq u M) (hv : 0 < truncatedParityNormSq v M)
    (hU : oscillatorTrialEnergy η w (2*M+1) (parityWave false u) < c*truncatedParityNormSq u M)
    (hV : oscillatorTrialEnergy η w (2*M+1) (parityWave true v) < c*truncatedParityNormSq v M) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
      ∀ i, ∃ j ≠ i, hH.eigenvalues j + η*(N:ℝ) ≤ c :=
  collectiveParity_two_probe_bound_mono η w w c le_rfl M u v hu hv hU hV

#print axioms collectiveParity_two_probe_bound_mono
#print axioms collectiveParity_two_probe_bound
end SignedTFIM
