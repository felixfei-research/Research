import ChasmanActualBallSpectralFluxConverse

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal Convolution
set_option maxHeartbeats 3000000

/-- Genuine L² functions on the unit ball are identified by compact C¹
tests, proved here using the actual local convolution and the true L²
approximate-identity result. This closes a weak-jet uniqueness issue
without assuming a distribution/Sobolev quotient model. -/
theorem plate_ball_test_annihilator_zero {d:ℕ}(D:(Fin d→ℝ)→ℝ)
    (hD:MemLp D 2 (volume.restrict (actualOriginBall d)))
    (hTest:∀φ:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      tsupport φ⊆actualOriginBall d→(∫x in actualOriginBall d,D x*φ x)=0):
    D=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0) := by
  let Ω:=actualOriginBall d
  let D0:=plateZeroExtend hD
  have hΩ:MeasurableSet Ω:=actual_originBall_measurable d
  have hD0:MemLp D0 2 volume:=plateZeroExtend_memLp hΩ hD
  have hD0m:Measurable D0:=plateZeroExtend_measurable hΩ hD
  have hInner(R:ℝ)(hR:R<1):(∫x in actualRadiusBall d R,D x^2)=0:=by
    have hNon:0≤(∫x in actualRadiusBall d R,D x^2):=integral_nonneg (fun _=>sq_nonneg _)
    apply le_antisymm _ hNon
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ0,hδ0,hApp⟩:=actual_plate_global_L2_approximate_identity volume D0 hD0 hD0m hε
    let δgap:=(1-R)/(2*((d:ℝ)+1))
    have hδgap:0<δgap:=div_pos (sub_pos.mpr hR) (by positivity)
    let δ:=min δ0 δgap
    have hδ:0<δ:=lt_min hδ0 hδgap
    have hgap:R+((d:ℝ)+1)*δ<1:=by
      have H:=mul_le_mul_of_nonneg_left (min_le_right δ0 δgap) (show 0≤(d:ℝ)+1 by positivity)
      have E:((d:ℝ)+1)*δgap=(1-R)/2:=by unfold δgap;field_simp
      rw [E] at H
      change ((d:ℝ)+1)*δ≤(1-R)/2 at H
      linarith
    obtain ⟨φ,hφ,hφS,hφP,hMass,hSupp⟩:=plate_normalized_mollifier (d:=d) hδ
    let g:=plateScalarConvolution volume D0 φ
    have hG:=hApp φ hφ hφS hφP hMass (fun y hy=>hSupp y ((min_le_left δ0 δgap).trans hy))
    have hZero(x:Fin d→ℝ)(hx:x∈actualRadiusBall d R):g x=0:=by
      let ψ:=fun y:(Fin d→ℝ)=>φ (x-y)
      have hψ:ContDiff ℝ 1 ψ:=hφ.comp (contDiff_const.sub contDiff_id)
      have hψS:HasCompactSupport ψ:=by
        let e:Homeomorph (Fin d→ℝ) (Fin d→ℝ):=(Homeomorph.neg _).trans (Homeomorph.addLeft x)
        have he:ψ=φ∘e:=by funext y;simp [ψ,e,sub_eq_add_neg]
        rw [he];exact hφS.comp_homeomorph e
      have hψΩ:tsupport ψ⊆Ω:=plate_reflected_kernel_support hgap hx hSupp
      have H:=hTest ψ hψ hψS hψΩ
      have E:(∫y in Ω,D y*ψ y)=(∫y in Ω,D0 y*ψ y):=by
        apply integral_congr_ae
        filter_upwards [plateZeroExtend_ae hΩ hD] with y hy
        change D y*ψ y=plateZeroExtend hD y*ψ y
        rw [hy]
      rw [E,setIntegral_eq_integral_of_forall_compl_eq_zero] at H
      · exact H
      · intro y hy
        change y∉actualOriginBall d at hy
        simp [D0,plateZeroExtend,hy]
    have hAE:plateZeroExtend hD=ᵐ[volume.restrict (actualRadiusBall d R)] D:=
      ae_mono (Measure.restrict_mono (radiusBall_subset_origin hR.le) le_rfl) (plateZeroExtend_ae hΩ hD)
    have E:(∫x in actualRadiusBall d R,D x^2)=
        ∫x in actualRadiusBall d R,(g x-D0 x)^2:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (actual_radiusBall_measurable d R),hAE] with x hx hDx
      rw [hZero x hx]
      change D x^2=(0-plateZeroExtend hD x)^2
      rw [hDx];ring
    rw [E,zero_add]
    exact (setIntegral_le_integral ((hG.1.sub hD0).integrable_sq)
      (Eventually.of_forall (fun x=>sq_nonneg _))).trans hG.2
  have Hlim:=plate_innerBall_integral_tendsto (d:=d) hD.integrable_sq
  have Hzero: (∫x in Ω,D x^2)=0:=by
    apply tendsto_nhds_unique Hlim
    have HT:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
    exact HT.congr' (Eventually.of_forall (fun n=>(hInner _ (plate_innerRadius_lt_one n)).symm))
  have hAE:∀ᵐ x ∂volume.restrict Ω,D x^2=0:=
    (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (D x)) hD.integrable_sq).1 Hzero
  filter_upwards [hAE] with x hx
  exact pow_eq_zero hx

/-- Actual weak first derivatives of AE-equal L² fields are AE-equal.
All test products are integrable, not merely formal Bochner expressions. -/
theorem plate_ball_weak_partial_unique {d:ℕ}(j:Fin d)
    {F F' D D':(Fin d→ℝ)→ℝ}
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)] F')
    (hD:MemLp D 2 (volume.restrict (actualOriginBall d)))
    (hD':MemLp D' 2 (volume.restrict (actualOriginBall d)))
    (hW:PlateWeakPartialOn (actualOriginBall d) j F D)
    (hW':PlateWeakPartialOn (actualOriginBall d) j F' D'):
    D=ᵐ[volume.restrict (actualOriginBall d)] D':=by
  let Ω:=actualOriginBall d
  let μ:Measure (Fin d→ℝ):=volume.restrict Ω
  have ha:=plate_ball_test_annihilator_zero (D-D') (hD.sub hD') (by
    intro φ hφ hφS hφΩ
    have H:=hW φ hφ hφS hφΩ
    have H':=hW' φ hφ hφS hφΩ
    have E:(∫x in Ω,F x*platePartial φ j x)=(∫x in Ω,F' x*platePartial φ j x):=by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [hx]
    change (∫x in Ω,F x*platePartial φ j x)=-(∫x in Ω,D x*φ x) at H
    change (∫x in Ω,F' x*platePartial φ j x)=-(∫x in Ω,D' x*φ x) at H'
    rw [H,H'] at E
    have hφL:MemLp φ 2 μ:=by
      change MemLp φ 2 (volume.restrict (actualOriginBall d))
      rw [actual_originBall_eq_radiusBall]
      exact plate_memLp_continuous_radiusBall hφ.continuous
    have hI:Integrable (fun x=>D x*φ x) μ:=hD.integrable_mul hφL
    have hI':Integrable (fun x=>D' x*φ x) μ:=hD'.integrable_mul hφL
    change (∫x,((D x-D' x)*φ x) ∂μ)=0
    simp_rw [sub_mul]
    rw [integral_sub hI hI'];linarith only [E])
  filter_upwards [ha] with x hx
  exact sub_eq_zero.mp hx

/-- Literal weak H² graphs over the unit ball have unique first and
second derivatives, modulo the actual restricted Lebesgue AE relation. -/
theorem plate_ball_weakH2_jet_unique {d:ℕ}
    {F F':(Fin d→ℝ)→ℝ}{G G':Fin d→(Fin d→ℝ)→ℝ}
    {H H':Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hH':PlateWeakH2 (actualOriginBall d) F' G' H')
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)] F'):
    (∀j,G j=ᵐ[volume.restrict (actualOriginBall d)] G' j) ∧
      (∀j k,H j k=ᵐ[volume.restrict (actualOriginBall d)] H' j k):=by
  have hG(j:Fin d):G j=ᵐ[volume.restrict (actualOriginBall d)] G' j:=
    plate_ball_weak_partial_unique j hF (hH.2.1 j) (hH'.2.1 j) (hH.2.2.2.1 j) (hH'.2.2.2.1 j)
  exact ⟨hG,fun j k=>plate_ball_weak_partial_unique k (hG j)
    (hH.2.2.1 j k) (hH'.2.2.1 j k) (hH.2.2.2.2 j k) (hH'.2.2.2.2 j k)⟩

#print axioms plate_ball_weakH2_jet_unique
end
end ChasmanFreePlate
