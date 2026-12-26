import ChasmanActualWeakLines

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

def PlateWeakPartialOn {d:ℕ} (Ω:Set (Fin d→ℝ)) (j:Fin d)
    (F D:(Fin d→ℝ)→ℝ) : Prop :=
  ∀ φ:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→tsupport φ⊆Ω→
    (∫ x in Ω,F x*platePartial φ j x) = -(∫ x in Ω,D x*φ x)

theorem PlateWeakPartial.on_domain {d:ℕ} {Ω:Set (Fin d→ℝ)} {j:Fin d}
    {F D:(Fin d→ℝ)→ℝ} (h:PlateWeakPartial j F D):
    PlateWeakPartialOn Ω j F D := by
  intro φ hφ hφc hφΩ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact h φ hφ hφc
  · intro x hx
    have hz:φ x=0:=by
      by_contra hn;exact hx (hφΩ (subset_tsupport φ hn))
    simp [hz]
  · intro x hx
    have hz:fderiv ℝ φ x=0:=by
      by_contra hn;exact hx (hφΩ (support_fderiv_subset ℝ hn))
    simp [platePartial,hz]

/-- The actual real weak H² graph: all component fields are genuine
L² (including a.e. strong measurability of the fields themselves)
and each component is identified by distributional integration by parts
against every compactly supported C¹ test in the domain. -/
def PlateWeakH2 {d:ℕ} (Ω:Set (Fin d→ℝ))
    (F:(Fin d→ℝ)→ℝ) (G:Fin d→(Fin d→ℝ)→ℝ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ) : Prop :=
  MemLp F 2 (volume.restrict Ω) ∧
  (∀ j,MemLp (G j) 2 (volume.restrict Ω)) ∧
  (∀ j k,MemLp (H j k) 2 (volume.restrict Ω)) ∧
  (∀ j,PlateWeakPartialOn Ω j F (G j)) ∧
  (∀ j k,PlateWeakPartialOn Ω k (G j) (H j k))

def plateWeakEnergy {d:ℕ} (σ τ:ℝ)
    (G:Fin d→(Fin d→ℝ)→ℝ) (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (x:Fin d→ℝ):ℝ :=
  (1-σ)*(∑ j,∑ k,(H j k x)^2)+σ*(∑ j,H j j x)^2+τ*(∑ j,(G j x)^2)

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- Local boundedness of the literal coordinate fields for every
compact set. This is the actual source for their weak H² membership. -/
theorem actual_trial_local_bounds (hd:2≤d) (y:Fin d→ℝ)
    (K:Set (Fin d→ℝ)) (hK:IsCompact K):
    (∀ i,PlateBounded (volume.restrict K) (fun x => actualRadialTrial M.extρ (x-y) i)) ∧
    (∀ i j,PlateBounded (volume.restrict K) (fun x => actualTrialGradient M.extρ M.extA (x-y) i j)) ∧
    (∀ i j k,PlateBounded (volume.restrict K) (fun x => actualTrialHessian M.extρ M.extA M.extP (x-y) i j k)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hcont : Continuous (fun x:Fin d→ℝ=>actualRadius (x-y)):=
    actual_radius_continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨R,hR⟩:=hK.exists_bound_of_continuousOn hcont.continuousOn
  have hsupp:∀ᵐ x ∂volume.restrict K,0<actualRadius (x-y) ∧ actualRadius (x-y)≤max 1 R:=by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet,actual_pos_radius_ae (volume.restrict K) y] with x hx hx'
    have H:=hR x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx'.le] at H
    exact ⟨hx',H.trans (le_max_right _ _)⟩
  exact M.actual_bounded_coordinate_jets (volume.restrict K) y (le_max_left 1 R) hsupp

/-- Entire-space weak identities for the actual coordinate trials,
including the matched sphere interface and the null centre. -/
theorem actual_trial_weak_partials (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    (y:Fin d→ℝ) (i:Fin d):
    (∀ j,PlateWeakPartial j (fun x=>actualRadialTrial M.extρ (x-y) i)
      (fun x=>actualTrialGradient M.extρ M.extA (x-y) i j)) ∧
    (∀ j k,PlateWeakPartial k (fun x=>actualTrialGradient M.extρ M.extA (x-y) i j)
      (fun x=>actualTrialHessian M.extρ M.extA M.extP (x-y) i j k)) := by
  have E(x:Fin d→ℝ)(j:Fin d)(t:ℝ):
      actualRadialCoordinate x j t-y=actualRadialCoordinate (x-y) j t:=by
    funext k
    simp only [actualRadialCoordinate,Pi.sub_apply]
    ring
  have hr(x:Fin d→ℝ)(hx:x≠y):0<actualRadius (x-y):=
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).trans_le (actual_radius_dominates_norm _)
  refine ⟨?_,?_⟩
  · intro j
    apply actual_weak_of_coordinate_fields hd j _ _ y
    · exact fun K hK=>(M.actual_trial_local_bounds hd y K hK).1 i
    · exact fun K hK=>(M.actual_trial_local_bounds hd y K hK).2.1 i j
    · intro x hx
      simp_rw [E]
      exact (M.actual_matched_trial_jets hd hs hτ hsD hc hc' hCJ hCI (x-y) (hr x hx) i j j).1
  · intro j k
    apply actual_weak_of_coordinate_fields hd k _ _ y
    · exact fun K hK=>(M.actual_trial_local_bounds hd y K hK).2.1 i j
    · exact fun K hK=>(M.actual_trial_local_bounds hd y K hK).2.2 i j k
    · intro x hx
      simp_rw [E]
      exact (M.actual_matched_trial_jets hd hs hτ hsD hc hc' hCJ hCI (x-y) (hr x hx) i j k).2

/-- Genuine weak H² membership on arbitrary bounded measurable domains,
not a variational testability hypothesis. -/
theorem actual_trial_weak_H2 (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    (Ω:Set (Fin d→ℝ)) (hΩ:MeasurableSet Ω) (hbounded:Bornology.IsBounded Ω)
    (y:Fin d→ℝ) (i:Fin d):
    PlateWeakH2 Ω (fun x=>actualRadialTrial M.extρ (x-y) i)
      (fun j x=>actualTrialGradient M.extρ M.extA (x-y) i j)
      (fun j k x=>actualTrialHessian M.extρ M.extA M.extP (x-y) i j k) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  letI : IsFiniteMeasure (volume.restrict Ω):=⟨by
    rw [Measure.restrict_apply_univ];exact hbounded.measure_lt_top⟩
  have hcont : Continuous (fun x:Fin d→ℝ=>actualRadius (x-y)):=
    actual_radius_continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨R,hB⟩:=hbounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have hsupp:∀ᵐ x ∂volume.restrict Ω,0<actualRadius (x-y) ∧ actualRadius (x-y)≤max 1 R:=by
    filter_upwards [ae_restrict_mem hΩ,actual_pos_radius_ae (volume.restrict Ω) y] with x hx hx'
    have H:=hB x (subset_closure hx)
    rw [Real.norm_eq_abs,abs_of_nonneg hx'.le] at H
    exact ⟨hx',H.trans (le_max_right _ _)⟩
  obtain ⟨hf,hg,hh⟩:=M.actual_bounded_coordinate_jets (volume.restrict Ω) y (le_max_left 1 R) hsupp
  obtain ⟨hgj,hhjk⟩:=M.actual_trial_weak_partials hd hs hτ hsD hc hc' hCJ hCI y i
  exact ⟨(hf i).memLp_two,fun j=>(hg i j).memLp_two,fun j k=>(hh i j k).memLp_two,
    fun j=>(hgj j).on_domain,fun j k=>(hhjk j k).on_domain⟩

/-- Ball translation is literal Lebesgue change of variables. -/
private theorem actual_ball_integral_translate (y:Fin d→ℝ) (f:(Fin d→ℝ)→ℝ):
    (∫ x in actualCenteredUnitBall y,f (x-y))=(∫ x in actualCenteredUnitBall (0:Fin d→ℝ),f x):=by
  let e:=MeasurableEquiv.addRight (-y)
  have hp:=measurePreserving_add_right (volume:Measure (Fin d→ℝ)) (-y)
  have E:actualCenteredUnitBall y=(fun x=>x + -y) ⁻¹' actualCenteredUnitBall (0:Fin d→ℝ):=by
    ext x;simp [actualCenteredUnitBall,sub_eq_add_neg]
  rw [E]
  simpa only [sub_eq_add_neg] using hp.setIntegral_preimage_emb e.measurableEmbedding f (actualCenteredUnitBall (0:Fin d→ℝ))

private lemma actual_ball_bounded (y:Fin d→ℝ) : Bornology.IsBounded (actualCenteredUnitBall y) := by
  apply Metric.isBounded_ball.subset
  intro x hx
  change actualRadius (x-y)<1 at hx
  rw [Metric.mem_ball,dist_eq_norm]
  exact (actual_radius_dominates_norm _).trans_lt hx

/-- Physical Chasman comparison relative only to the indicated regular
degree-one ball spectral realization and the ordinary variational lower
property on the entire real weak H² space. In particular the former
per-coordinate weak-test/form/integrability and Lebesgue geometric
premises are now proved, rather than postulated. The ball eigenmode
identification and its spectral-frequency input remain explicit. -/
theorem actual_free_plate_weakH2_lebesgue_relative
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω ωΩ C:ℝ} (hC:0<C)
    (hσ:c=((d:ℝ)-1)*σ) (hσlo: -1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hω:ω=s*(s+τ)) (hAff:ω≤actualAffineBallRayleigh d τ C)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (horig:M.ρ 0=0)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualCenteredUnitBall (0:Fin d→ℝ)))
    (hRayleigh:∀ (F:(Fin d→ℝ)→ℝ) (G:Fin d→(Fin d→ℝ)→ℝ)
        (H:Fin d→Fin d→(Fin d→ℝ)→ℝ),
      PlateWeakH2 Ω F G H→(∫ x in Ω,F x)=0→
      ωΩ*(∫ x in Ω,(F x)^2)≤∫ x in Ω,plateWeakEnergy σ τ G H x)
    (hEigen:∀ i:Fin d,
      (∫ x in actualCenteredUnitBall (0:Fin d→ℝ),actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i)=
        ω*(∫ x in actualCenteredUnitBall (0:Fin d→ℝ),actualPlateTrialMass M.extρ x i)):
    ωΩ≤ω ∧ (ωΩ=ω→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial M.extρ (x-y) i)=0 := by
  have hop:IsOpen Ω:=hΩ.symm ▸ isOpen_interior
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hclo:-1<c:=by
    rw [hσ]
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  have hchi:c<(d:ℝ)-1:=by
    rw [hσ]
    nlinarith [mul_lt_mul_of_pos_left hσhi hm]
  have hAff':ω≤τ*((d:ℝ)+2):=by
    rwa [actual_affine_ball_rayleigh_value hd hC] at hAff
  have hsD: s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω hAff').1
  apply M.actual_free_plate_lebesgue_relative hd hs hτ hCJ hCI hC hσ hσlo hσhi hω hAff hShear horig Ω hΩ hbounded hnonempty hVol
  · intro y i
    obtain ⟨hE,hM⟩:=M.actual_form_integrable_on_bounded_lebesgue hd Ω hop.measurableSet hbounded y σ τ i
    refine ⟨hE,hM,?_⟩
    intro hmean
    exact hRayleigh _ _ _ (M.actual_trial_weak_H2 hd hs hτ hsD hclo hchi hCJ hCI Ω hop.measurableSet hbounded y i) hmean
  · intro y i
    obtain ⟨hE,hM⟩:=M.actual_form_integrable_on_bounded_lebesgue hd (actualCenteredUnitBall y)
      (actual_unit_ball_measurable y) (actual_ball_bounded y) y σ τ i
    refine ⟨hE,hM,?_⟩
    rw [actual_ball_integral_translate y (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i),
        actual_ball_integral_translate y (fun x=>actualPlateTrialMass M.extρ x i)]
    exact hEigen i

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_trial_weak_partials
#print axioms ActualRegularBesselMode.actual_trial_weak_H2
#print axioms ActualRegularBesselMode.actual_free_plate_weakH2_lebesgue_relative
end
end ChasmanFreePlate
