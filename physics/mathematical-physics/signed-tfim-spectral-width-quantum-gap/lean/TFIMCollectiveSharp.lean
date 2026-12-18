import TFIMCollectiveWidth
import TFIMCollectiveTwoProbe
import TFIMCollectiveOscillatorMatch
import TFIMFullGap

namespace SignedTFIM
open scoped BigOperators Matrix Topology
open Filter

/-- Subcritical collective excited-energy bound for all sufficiently large finite spin volumes. -/
theorem collective_excited_energy_upper_mono (η w W ε : ℝ) (hwW : w ≤ W) (hη : 0 < η) (hw : 0 < w)
    (hwη : w < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) W) (fun _ => 0) (fun _ => η)
      ∀ i, ∃ j ≠ i, hH.eigenvalues j + η*(N:ℝ) ≤ 3*Real.sqrt (η*(η-w))-η+ε := by
  let κ := Real.sqrt (η*(η-w))
  let c := 3*κ-η+ε
  let r := squeezingRatio η w
  let u := squeezedTrial r false
  let v := squeezedTrial r true
  have hk : 0 ≤ κ := Real.sqrt_nonneg _
  have hC0 : (2*parityOffset false+1)*κ-η < c := by
    simp [parityOffset,c]
    linarith
  have hC1 : (2*parityOffset true+1)*κ-η < c := by
    simp [parityOffset,c]
    linarith
  have hU := (truncatedParityRayleigh_tendsto η w hη hw hwη false).eventually_lt_const hC0
  have hV := (truncatedParityRayleigh_tendsto η w hη hw hwη true).eventually_lt_const hC1
  obtain ⟨M,hUM,hVM⟩ := (hU.and hV).exists
  have hu : 0 < truncatedParityNormSq u M := lt_of_lt_of_le zero_lt_one (truncatedParityNormSq_pos r false M)
  have hv : 0 < truncatedParityNormSq v M := lt_of_lt_of_le zero_lt_one (truncatedParityNormSq_pos r true M)
  change truncatedParityEnergy η w false u M / truncatedParityNormSq u M < c at hUM
  change truncatedParityEnergy η w true v M / truncatedParityNormSq v M < c at hVM
  exact collectiveParity_two_probe_bound_mono η w W c hwW M u v hu hv
    (by rw [oscillatorTrialEnergy_eq_truncatedParity]; exact (div_lt_iff₀ hu).mp hUM)
    (by rw [oscillatorTrialEnergy_eq_truncatedParity]; exact (div_lt_iff₀ hv).mp hVM)


theorem collective_excited_energy_upper (η w ε : ℝ) (hη : 0 < η) (hw : 0 < w)
    (hwη : w < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
      ∀ i, ∃ j ≠ i, hH.eigenvalues j + η*(N:ℝ) ≤ 3*Real.sqrt (η*(η-w))-η+ε :=
  collective_excited_energy_upper_mono η w w ε le_rfl hη hw hwη hε

#print axioms collective_excited_energy_upper


theorem collective_excited_energy_upper_nonneg (η w ε : ℝ) (hη : 0 < η) (hw : 0 ≤ w)
    (hwη : w < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
      ∀ i, ∃ j ≠ i, hH.eigenvalues j + η*(N:ℝ) ≤ 3*Real.sqrt (η*(η-w))-η+ε := by
  rcases hw.eq_or_lt with h0|hpos
  · subst w
    have hκ : Real.sqrt (η*(η-0))=η := by rw [sub_zero,← pow_two,Real.sqrt_sq hη.le]
    rw [hκ]
    have hn : truncatedParityNormSq (fun _ => 1) 0=1 := by norm_num [truncatedParityNormSq]
    refine collectiveParity_two_probe_bound η 0 (3*η-η+ε) 0 (fun _=>1) (fun _=>1)
      (by rw [hn]; norm_num) (by rw [hn]; norm_num) ?_ ?_
    · rw [oscillatorTrialEnergy_eq_truncatedParity,hn]
      simp [truncatedParityEnergy,fockParityDiag,parityOffset]
      linarith
    · rw [oscillatorTrialEnergy_eq_truncatedParity,hn]
      simp [truncatedParityEnergy,fockParityDiag,parityOffset]
      linarith
  · exact collective_excited_energy_upper η w ε hη hpos hwη hε

/-- At critical coupling the two lowest energies of the full finite matrix have
    vanishing separation. No symmetry-sector restriction is imposed. -/
theorem collective_critical_gap_upper (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) η) (fun _ => 0) (fun _ => η)
      ∀ i, (∀ k, hH.eigenvalues i ≤ hH.eigenvalues k) →
        ∃ j ≠ i, hH.eigenvalues j-hH.eigenvalues i ≤ ε := by
  let d := min (η/2) ((ε/6)^2/η)
  let w := η-d
  have hd : 0<d := by
    apply lt_min <;> positivity
  have hdη : d ≤ η/2 := min_le_left _ _
  have hw : 0<w := by unfold w; linarith
  have hwη : w<η := by unfold w; linarith
  have hs : η*(η-w) ≤ (ε/6)^2 := by
    have hD := mul_le_mul_of_nonneg_left (min_le_right (η/2) ((ε/6)^2/η)) hη.le
    have hE : η*((ε/6)^2/η)=(ε/6)^2 := by field_simp
    change η*d ≤ _ at hD
    rw [hE] at hD
    simpa [w] using hD
  have hκ : Real.sqrt (η*(η-w)) ≤ ε/6 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,hs⟩
  have hU := collective_excited_energy_upper_mono η w η (ε/2) hwη.le hη hw hwη (by positivity)
  filter_upwards [eventually_ge_atTop 1,hU] with N hN hUN
  haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  dsimp only at hUN ⊢
  intro i hi
  have hL := collectiveGroundEnergy_threshold_lower (N := Fin N) η hη i hi
  rw [Fintype.card_fin] at hL
  obtain ⟨j,hji,hj⟩ := hUN i
  exact ⟨j,hji,by linarith⟩

/-- The approximating rank-one sequence has full spectral gap at most the sharp
    rate plus any positive tolerance for all sufficiently large volumes. -/
theorem collective_subcritical_gap_upper (η w ε : ℝ) (hη : 0 < η) (hw : 0 ≤ w)
    (hwη : w < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
      ∀ i, (∀ k, hH.eigenvalues i ≤ hH.eigenvalues k) →
        ∃ j ≠ i, hH.eigenvalues j-hH.eigenvalues i ≤ 2*Real.sqrt (η*(η-w))+ε := by
  let κ := Real.sqrt (η*(η-w))
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv := (tendsto_inv_atTop_zero.comp hNat).const_mul (κ*w/(η-w))
  have hB : Tendsto (fun N : ℕ => κ*w/((N:ℝ)*(η-w))) atTop (𝓝 0) := by
    have hEq (N : ℕ) : (κ*w/(η-w))*(N:ℝ)⁻¹ = κ*w/((N:ℝ)*(η-w)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]
    have hInv' : Tendsto (fun N : ℕ => (κ*w/(η-w))*(N:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using hInv
    simpa only [hEq] using hInv'
  have hU := collective_excited_energy_upper_nonneg η w (ε/2) hη hw hwη (by positivity)
  have hB' := hB.eventually_lt_const (show 0<ε/2 by positivity)
  filter_upwards [eventually_ge_atTop 1,hU,hB'] with N hN hUN hBN
  haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  dsimp only at hUN ⊢
  intro i hi
  have hL := collectiveGroundEnergy_lower_subcritical (N := Fin N) η w hη hw hwη i hi
  rw [Fintype.card_fin] at hL
  change κ*(1-w/((N:ℝ)*(η-w)))-η ≤ _ at hL
  rw [mul_sub,mul_one,← mul_div_assoc] at hL
  obtain ⟨j,hji,hj⟩ := hUN i
  exact ⟨j,hji,by change _ ≤ 2*κ+ε; linarith⟩

#print axioms collective_critical_gap_upper
#print axioms collective_subcritical_gap_upper

theorem leastField_uniform {S : Type*} [Fintype S] [Nonempty S] (η : ℝ) :
    leastField (fun _ : S => η) = η := by
  unfold leastField
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (fun _ : S => η)) (Finset.univ_nonempty.image _))
  exact hi.symm

/-- The collective rank-one family really has width w. For every subcritical
    width its full physical spectral gap converges to the universal bound. The
    two inequalities are expressed directly on actual eigenvalue indices. -/
theorem collective_subcritical_gap_sharp (η w ε : ℝ) (hη : 0 < η) (hw : 0 ≤ w)
    (hwη : w < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let hH := tfimMatrix_hermitian (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
      ∀ i, (∀ k, hH.eigenvalues i ≤ hH.eigenvalues k) →
        (∀ j ≠ i, 2*Real.sqrt (η*(η-w)) ≤ hH.eigenvalues j-hH.eigenvalues i) ∧
          ∃ j ≠ i, hH.eigenvalues j-hH.eigenvalues i ≤ 2*Real.sqrt (η*(η-w))+ε := by
  have hU := collective_subcritical_gap_upper η w ε hη hw hwη hε
  filter_upwards [eventually_ge_atTop 2,hU] with N hN hUN
  haveI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let J := collectiveInteraction (Fin N) w
  let hJ := collectiveInteraction_hermitian (Fin N) w
  have hWidth : interactionWidth J hJ = w := collectiveInteraction_width hN w hw
  have hWidthLt : interactionWidth J hJ < leastField (fun _ : Fin N => η) := by
    rwa [hWidth,leastField_uniform]
  obtain ⟨i₀,hi₀⟩ := signedTFIM_sharp_quantum_lower_gap J hJ (fun _=>η) (fun _=>0) hWidthLt
  have hRate : sharpRate J hJ (fun _ : Fin N => η) = 2*Real.sqrt (η*(η-w)) := by
    unfold sharpRate
    rw [hWidth,leastField_uniform]
  simp_rw [hRate] at hi₀
  let hH := tfimMatrix_hermitian J (fun _ => 0) (fun _ => η)
  change ∀ i, (∀ k,hH.eigenvalues i≤hH.eigenvalues k) → _ at hUN ⊢
  intro i hi
  have hgap : 0 < 2*Real.sqrt (η*(η-w)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hη (sub_pos.mpr hwη)))
  have hEq : i=i₀ := by
    by_contra hne
    have hu := hi₀ i hne
    have hl := hi i₀
    change 2*Real.sqrt (η*(η-w)) ≤ hH.eigenvalues i-hH.eigenvalues i₀ at hu
    linarith
  subst i
  exact ⟨hi₀,hUN i₀ hi⟩

#print axioms collective_subcritical_gap_sharp
end SignedTFIM
