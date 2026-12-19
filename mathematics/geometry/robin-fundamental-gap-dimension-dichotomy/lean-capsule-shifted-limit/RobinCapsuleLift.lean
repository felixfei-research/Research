import RobinCapsuleProjection

open Filter Set Topology

noncomputable section
namespace RobinCapsule

variable {H K : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The lift has the one transverse mode in the strip, and the same
mode extended constantly in the axial direction in either cap. The
fixed unit cap extension estimates are imposed on the bulk, trace
and derivative, not on the shifted lift energy. -/
structure CapsuleFixedProfileLift (d : ℕ) (β : ℝ) (H K : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] where
  ε : ℕ→ℝ
  ℓ : ℕ→ℝ
  κ : ℕ→ℝ
  profileAxial : ℕ→ℝ
  endpoint : Bool→ℕ→ℝ
  liftedMass : ℕ→ℝ
  liftedShifted : ℕ→ℝ
  capTransverse : ℕ→H
  capTrace : ℕ→K
  capGradNormSq : ℕ→ℝ
  bulkUnit : H
  traceUnit : K
  εpos : ∀ n, 0<ε n
  ℓpos : ∀ n, 0<ℓ n
  thin : Tendsto ε atTop (𝓝 0)
  axialRescale : Tendsto ℓ atTop (𝓝 1)
  shiftedTransverse : Tendsto κ atTop (𝓝 ((d+1 : ℕ)*β))
  bulkUnitEq : ‖bulkUnit‖^2=capBulk d
  traceUnitEq : ‖traceUnit‖^2=(d+2 : ℕ)*capBulk d
  capGradNonneg : ∀ n, 0≤capGradNormSq n
  capExtension : ∃ C : ℝ, 0≤C ∧ ∀ n,
    ‖capTransverse n-((Real.sqrt (omegaCross d))⁻¹ : ℝ) • bulkUnit‖ ≤ C*ε n ∧
    ‖capTrace n-((Real.sqrt (omegaCross d))⁻¹ : ℝ) • traceUnit‖ ≤ C*ε n ∧
    capGradNormSq n≤C*(ε n)^2
  profileBounded : ∃ C : ℝ, 0≤C ∧ ∀ n, |profileAxial n|≤C ∧ ∀ j, |endpoint j n|≤C
  liftedMassEq : ∀ n, liftedMass n=ℓ n+
    ε n*‖capTransverse n‖^2*((endpoint false n)^2+(endpoint true n)^2)
  liftedShiftedEq : ∀ n, liftedShifted n=profileAxial n/ℓ n+
    (capGradNormSq n/ε n+β*‖capTrace n‖^2-κ n*‖capTransverse n‖^2)*
      ((endpoint false n)^2+(endpoint true n)^2)

theorem lifted_cap_endpoint_coeff_limit {d : ℕ} {β : ℝ}
    (U : CapsuleFixedProfileLift d β H K) :
    Tendsto (fun n => U.capGradNormSq n/U.ε n+β*‖U.capTrace n‖^2-U.κ n*‖U.capTransverse n‖^2)
      atTop (𝓝 (betaStar d β)) := by
  obtain ⟨C,hC,hExt⟩ := U.capExtension
  have ht : Tendsto (fun n => C*U.ε n) atTop (𝓝 0) := by simpa using U.thin.const_mul C
  have hb : Tendsto U.capTransverse atTop (𝓝 (((Real.sqrt (omegaCross d))⁻¹ : ℝ) • U.bulkUnit)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hExt n).1) ht)
  have hs : Tendsto U.capTrace atTop (𝓝 (((Real.sqrt (omegaCross d))⁻¹ : ℝ) • U.traceUnit)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hExt n).2.1) ht)
  have hgrad : Tendsto (fun n => U.capGradNormSq n/U.ε n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (U.capGradNonneg n) (U.εpos n).le) _ ht
    intro n
    apply (div_le_iff₀ (U.εpos n)).2
    simpa only [pow_two,mul_assoc] using (hExt n).2.2
  have hh := (hgrad.add ((hs.norm.pow 2).const_mul β)).sub
    (U.shiftedTransverse.mul (hb.norm.pow 2))
  rw [zero_add] at hh
  have hω := (cap_bulk_pos d).trans (cap_bulk_lt_cross_volume d)
  have hnormBulk : ‖((Real.sqrt (omegaCross d))⁻¹ : ℝ) • U.bulkUnit‖^2 =
      ‖U.bulkUnit‖^2/omegaCross d := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hω.le]
    ring
  have hnormTrace : ‖((Real.sqrt (omegaCross d))⁻¹ : ℝ) • U.traceUnit‖^2 =
      ‖U.traceUnit‖^2/omegaCross d := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hω.le]
    ring
  rw [hnormBulk,hnormTrace,U.traceUnitEq,U.bulkUnitEq] at hh
  have hEq : β*((↑(d+2 : ℕ)*capBulk d)/omegaCross d)-
      (↑(d+1 : ℕ)*β)*(capBulk d/omegaCross d)=betaStar d β := by
    unfold betaStar
    push_cast
    ring
  rwa [hEq] at hh

theorem lifted_profile_energy_error_zero {d : ℕ} {β : ℝ}
    (U : CapsuleFixedProfileLift d β H K) :
    Tendsto (fun n => U.liftedShifted n -
      (U.profileAxial n+betaStar d β*((U.endpoint false n)^2+(U.endpoint true n)^2))) atTop (𝓝 0) ∧
    Tendsto U.liftedMass atTop (𝓝 1) := by
  obtain ⟨C,hC,hB⟩ := U.profileBounded
  let S := fun n => (U.endpoint false n)^2+(U.endpoint true n)^2
  have hS : ∀ᶠ n in atTop, |S n|≤2*C^2 := by
    apply Eventually.of_forall
    intro n
    rw [abs_of_nonneg (by unfold S; positivity)]
    have h (j : Bool) := pow_le_pow_left₀ (abs_nonneg _) ((hB n).2 j) 2
    simp only [sq_abs] at h
    dsimp [S]
    linarith [h false,h true]
  have h₁ := (U.axialRescale.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [inv_one,sub_self] at h₁
  have h₁' := tendsto_zero_of_bound_times_null _ _ h₁ (M := C)
    (Eventually.of_forall (fun n => (hB n).1))
  have h₂ := (lifted_cap_endpoint_coeff_limit U).sub (tendsto_const_nhds (x := betaStar d β))
  rw [sub_self] at h₂
  have h₂' := tendsto_zero_of_bound_times_null _ _ h₂ hS
  constructor
  · have hsum := h₁'.add h₂'
    rw [zero_add] at hsum
    apply hsum.congr
    intro n
    rw [U.liftedShiftedEq]
    dsimp [S]
    simp only [Pi.sub_apply,div_eq_mul_inv]
    ring
  · obtain ⟨M,hM,hE⟩ := U.capExtension
    have ht : Tendsto (fun n => M*U.ε n) atTop (𝓝 0) := by simpa using U.thin.const_mul M
    have hb : Tendsto U.capTransverse atTop (𝓝 (((Real.sqrt (omegaCross d))⁻¹ : ℝ) • U.bulkUnit)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hE n).1) ht)
    obtain ⟨W,hW,hBW⟩ := real_tendsto_eventually_bounded (hb.norm.pow 2)
    have he : ∀ᶠ n in atTop, |‖U.capTransverse n‖^2*S n|≤W*(2*C^2) := by
      filter_upwards [hS,hBW] with _ h1 h2
      rw [abs_mul]
      exact mul_le_mul h2 h1 (abs_nonneg _) hW
    have hsmall := tendsto_zero_of_bound_times_null _ _ U.thin he
    have h := U.axialRescale.add hsmall
    rw [add_zero] at h
    apply h.congr
    intro n
    rw [U.liftedMassEq]
    unfold S
    ring

#print axioms lifted_profile_energy_error_zero
end RobinCapsule
