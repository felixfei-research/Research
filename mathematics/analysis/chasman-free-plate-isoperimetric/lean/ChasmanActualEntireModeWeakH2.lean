import ChasmanActualRegularBesselConstructor

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 2600000

theorem actual_mode_dd_zero (β z C:ℝ):actualBesselModeDD β z C 0=0:=by
  unfold actualBesselModeDD
  have H(n:ℕ):actualBesselModeDDTerm β z C n 0=0:=by
    cases n with
    | zero=>simp [actualBesselModeDDTerm]
    | succ n=>
      have hn:2*(n+1)-1≠0:=by omega
      simp [actualBesselModeDDTerm,zero_pow hn]
  simp_rw [H]
  simp

theorem actual_mode_ODE_global {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    actualBesselModeDD β z C r=
      (2*β-1)*radialQ (actualBesselMode β z C) (actualBesselModeD β z C) r+
      z*actualBesselMode β z C r:=by
  by_cases h:r=0
  · subst r; simp [actual_mode_dd_zero,actual_mode_zero,radialQ]
  · exact actual_mode_ODE hβ z C h

theorem actual_mode_profiles_continuous {β:ℝ} (hβ:0≤β) (z C:ℝ):
    Continuous (actualBesselMode β z C) ∧ Continuous (actualBesselModeD β z C) ∧
    Continuous (radialQ (actualBesselMode β z C) (actualBesselModeD β z C)) ∧
    Continuous (actualBesselModeDD β z C):=by
  have hF:Continuous (actualBesselMode β z C):=continuous_iff_continuousAt.mpr
    (fun r=>(actual_mode_derivatives hβ z C r).1.continuousAt)
  have hA:Continuous (actualBesselModeD β z C):=continuous_iff_continuousAt.mpr
    (fun r=>(actual_mode_derivatives hβ z C r).2.continuousAt)
  have hNext:Continuous (actualBesselMode (β+1) z C):=continuous_iff_continuousAt.mpr
    (fun r=>(actual_mode_derivatives (by linarith : 0≤β+1) z C r).1.continuousAt)
  have hq:Continuous (radialQ (actualBesselMode β z C) (actualBesselModeD β z C)):=by
    rw [funext (actual_mode_q_identity hβ z C)]
    exact continuous_const.mul hNext
  have hP:Continuous (actualBesselModeDD β z C):=by
    rw [funext (actual_mode_ODE_global hβ z C)]
    exact (continuous_const.mul hq).add (continuous_const.mul hF)
  exact ⟨hF,hA,hq,hP⟩

private lemma plateBounded_of_continuous_compact {d:ℕ} (K:Set (Fin d→ℝ)) (hK:IsCompact K)
    (F:(Fin d→ℝ)→ℝ) (hF:Continuous F):
    PlateBounded (volume.restrict K) F:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨hF.measurable.aestronglyMeasurable,max 0 C,le_max_left _ _,?_⟩
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  exact (hC x hx).trans (le_max_right _ _)

private lemma PlateBounded.mono_measure' {X:Type*} [MeasurableSpace X] {μ ν:Measure X}
    {F:X→ℝ} (h:PlateBounded ν F) (hle:μ≤ν):PlateBounded μ F:=by
  obtain ⟨hm,C,hC,hb⟩:=h
  exact ⟨hm.mono_measure hle,C,hC,ae_mono hle hb⟩

/-- Entire-mode trial jets on every compact set (no exterior
continuation, no first-mode derivative nonzero condition). -/
theorem actual_mode_trial_local_bounds {d:ℕ} (hd:2≤d) {β:ℝ} (hβ:0≤β) (z C:ℝ)
    (K:Set (Fin d→ℝ)) (hK:IsCompact K):
    (∀ i, PlateBounded (volume.restrict K) (fun x=>actualRadialTrial (actualBesselMode β z C) x i)) ∧
    (∀ i j, PlateBounded (volume.restrict K) (fun x=>actualTrialGradient
      (actualBesselMode β z C) (actualBesselModeD β z C) x i j)) ∧
    (∀ i j k, PlateBounded (volume.restrict K) (fun x=>actualTrialHessian
      (actualBesselMode β z C) (actualBesselModeD β z C) (actualBesselModeDD β z C) x i j k)):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let μ:Measure (Fin d→ℝ):=volume.restrict K
  let r : (Fin d→ℝ)→ℝ:=actualRadius
  let ρ:=actualBesselMode β z C
  let A:=actualBesselModeD β z C
  let P:=actualBesselModeDD β z C
  let q:=radialQ ρ A
  obtain ⟨hcρ,hcA,hcq,hcP⟩:=actual_mode_profiles_continuous hβ z C
  have hr:Continuous r:=actual_radius_continuous
  have hρ:PlateBounded μ (fun x=>ρ (r x)):=plateBounded_of_continuous_compact K hK _ (hcρ.comp hr)
  have hA:PlateBounded μ (fun x=>A (r x)):=plateBounded_of_continuous_compact K hK _ (hcA.comp hr)
  have hP:PlateBounded μ (fun x=>P (r x)):=plateBounded_of_continuous_compact K hK _ (hcP.comp hr)
  have hq:PlateBounded μ (fun x=>q (r x)):=plateBounded_of_continuous_compact K hK _ (hcq.comp hr)
  have hR:PlateBounded μ r:=plateBounded_of_continuous_compact K hK _ hr
  have hpos:∀ᵐ x ∂μ,0<r x:=by
    have H:=actual_pos_radius_ae μ (0:Fin d→ℝ)
    simpa [r,sub_zero] using H
  have hB:PlateBounded μ (fun x=>ρ (r x)/r x):=by
    apply (hA.add (hR.mul hq)).congr
    filter_upwards [hpos] with x hx
    change A (r x)+r x*radialQ ρ A (r x)=ρ (r x)/r x
    unfold radialQ radialB
    field_simp [hx.ne']
    <;> ring
  have he(i:Fin d):PlateBounded μ (fun x=>actualUnit x i):=by
    refine ⟨?_,1,zero_le_one,?_⟩
    · unfold actualUnit
      exact ((continuous_apply i).measurable.div hr.measurable).aestronglyMeasurable
    · filter_upwards [hpos] with x hx
      have H:=actual_unit_radius_norm x hx
      have H1:(actualUnit x i)^2≤1:=H ▸ Finset.single_le_sum
        (fun k _=>sq_nonneg (actualUnit x k)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    exact hρ.mul (he i)
  · intro i j
    exact (hB.mul (PlateBounded.const (actualDelta i j))).add
      (((hA.sub hB).mul (he i)).mul (he j))
  · intro i j k
    exact ((((hP.add ((PlateBounded.const 3).mul hq)).mul (he i)).mul (he j)).mul (he k)).sub
      (hq.mul ((((PlateBounded.const (actualDelta i j)).mul (he k)).add
      ((PlateBounded.const (actualDelta i k)).mul (he j))).add
      ((PlateBounded.const (actualDelta j k)).mul (he i))))

theorem actual_mode_trial_weak_partials {d:ℕ} (hd:2≤d) {β:ℝ} (hβ:0≤β) (z C:ℝ) (i:Fin d):
    (∀ j,PlateWeakPartial j (fun x=>actualRadialTrial (actualBesselMode β z C) x i)
      (fun x=>actualTrialGradient (actualBesselMode β z C) (actualBesselModeD β z C) x i j)) ∧
    (∀ j k,PlateWeakPartial k
      (fun x=>actualTrialGradient (actualBesselMode β z C) (actualBesselModeD β z C) x i j)
      (fun x=>actualTrialHessian (actualBesselMode β z C) (actualBesselModeD β z C) (actualBesselModeDD β z C) x i j k)):=by
  have hr(x:Fin d→ℝ)(hx:x≠0):0<actualRadius x:=
    (norm_pos_iff.mpr hx).trans_le (actual_radius_dominates_norm _)
  refine ⟨?_,?_⟩
  · intro j
    apply actual_weak_of_coordinate_fields hd j _ _ (0:Fin d→ℝ)
    · exact fun K hK=>(actual_mode_trial_local_bounds hd hβ z C K hK).1 i
    · exact fun K hK=>(actual_mode_trial_local_bounds hd hβ z C K hK).2.1 i j
    · intro x hx
      exact actual_trial_first_derivative _ _ x i j (hr x hx) (actual_mode_derivatives hβ z C (actualRadius x)).1
  · intro j k
    apply actual_weak_of_coordinate_fields hd k _ _ (0:Fin d→ℝ)
    · exact fun K hK=>(actual_mode_trial_local_bounds hd hβ z C K hK).2.1 i j
    · exact fun K hK=>(actual_mode_trial_local_bounds hd hβ z C K hK).2.2 i j k
    · intro x hx
      obtain ⟨Dρ,DA⟩:=actual_mode_derivatives hβ z C (actualRadius x)
      exact actual_trial_second_derivative _ _ _ x i j k (hr x hx) Dρ DA

/-- Every pure regular Bessel coordinate trial belongs to the actual
weak H² graph, without needing any free-plate boundary condition. -/
theorem actual_mode_trial_weakH2 {d:ℕ} (hd:2≤d) {β:ℝ} (hβ:0≤β) (z C:ℝ) (i:Fin d):
    PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial (actualBesselMode β z C) x i)
      (fun j x=>actualTrialGradient (actualBesselMode β z C) (actualBesselModeD β z C) x i j)
      (fun j k x=>actualTrialHessian (actualBesselMode β z C) (actualBesselModeD β z C) (actualBesselModeDD β z C) x i j k):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by
    dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hK: IsCompact (closure (actualOriginBall d)) := (actual_originBall_bounded d).isCompact_closure
  have hle:μ≤volume.restrict (closure (actualOriginBall d)):=Measure.restrict_mono subset_closure le_rfl
  obtain ⟨hF,hG,hH⟩:=actual_mode_trial_local_bounds hd hβ z C _ hK
  obtain ⟨hG',hH'⟩:=actual_mode_trial_weak_partials hd hβ z C i
  exact ⟨((hF i).mono_measure' hle).memLp_two,
    fun j=>((hG i j).mono_measure' hle).memLp_two,
    fun j k=>((hH i j k).mono_measure' hle).memLp_two,
    fun j=>(hG' j).on_domain,fun j k=>(hH' j k).on_domain⟩

/-- Explicit physical energy/mass integrability for the same pure mode,
using the prior actual bounded-field machinery. -/
theorem actual_mode_trial_energy_mass_integrable {d:ℕ} (hd:2≤d) {β:ℝ} (hβ:0≤β)
    (z C σ τ:ℝ) (i:Fin d):
    IntegrableOn (fun x=>actualPlateTrialEnergy σ τ (actualBesselMode β z C)
      (actualBesselModeD β z C) (actualBesselModeDD β z C) x i) (actualOriginBall d) volume ∧
    IntegrableOn (fun x=>actualPlateTrialMass (actualBesselMode β z C) x i) (actualOriginBall d) volume:=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by
    dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hK: IsCompact (closure (actualOriginBall d)) := (actual_originBall_bounded d).isCompact_closure
  have hle:μ≤volume.restrict (closure (actualOriginBall d)):=Measure.restrict_mono subset_closure le_rfl
  obtain ⟨hF,hG,hH⟩:=actual_mode_trial_local_bounds hd hβ z C _ hK
  have hρ:= (hF i).mono_measure' hle
  have hA(j):= (hG i j).mono_measure' hle
  have hP(j k):= (hH i j k).mono_measure' hle
  refine ⟨?_,hρ.sq.integrable⟩
  unfold actualPlateTrialEnergy
  have hHess:PlateBounded μ (fun x=>∑ j:Fin d,∑ k:Fin d,(actualTrialHessian (actualBesselMode β z C)
      (actualBesselModeD β z C) (actualBesselModeDD β z C) x i j k)^2):=
    PlateBounded.sum Finset.univ _ (fun j _=>PlateBounded.sum Finset.univ _ (fun k _=>(hP j k).sq))
  have hLap:PlateBounded μ (fun x=>(∑ j:Fin d,actualTrialHessian (actualBesselMode β z C)
      (actualBesselModeD β z C) (actualBesselModeDD β z C) x i j j)^2):=
    (PlateBounded.sum Finset.univ _ (fun j _=>hP j j)).sq
  have hGrad:PlateBounded μ (fun x=>∑ j:Fin d,(actualTrialGradient (actualBesselMode β z C)
      (actualBesselModeD β z C) x i j)^2):=
    PlateBounded.sum Finset.univ _ (fun j _=>(hA j).sq)
  exact ((((PlateBounded.const (1-σ)).mul hHess).add ((PlateBounded.const σ).mul hLap)).add
    ((PlateBounded.const τ).mul hGrad)).integrable

#print axioms actual_mode_trial_weakH2
#print axioms actual_mode_trial_energy_mass_integrable
end
end ChasmanFreePlate
