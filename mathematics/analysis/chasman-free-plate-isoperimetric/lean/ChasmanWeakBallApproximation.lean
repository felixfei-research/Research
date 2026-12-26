import ChasmanLocalWeakMollification

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000

lemma radiusBall_subset_origin {d:ℕ}{R:ℝ}(hR:R≤1):
    actualRadiusBall d R⊆actualOriginBall d := by
  rw [actual_originBall_eq_radiusBall]
  exact fun _ hx=>lt_of_lt_of_le hx hR

lemma plate_memLp_continuous_radiusBall {d:ℕ}{R:ℝ}
    {f:(Fin d→ℝ)→ℝ}(hf:Continuous f):
    MemLp f 2 (volume.restrict (actualRadiusBall d R)) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  exact ((hf.pow 2).continuousOn.integrableOn_compact
    (actual_radiusBall_bounded d R).isCompact_closure).mono_set subset_closure

private lemma plate_restrict_error {d:ℕ}{R ε:ℝ}(hR:R≤1)
    {F f:(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hf:MemLp f 2 volume)
    (hErr:(∫x,(f x-plateZeroExtend hF x)^2)≤ε):
    (∫x in actualRadiusBall d R,(f x-F x)^2)≤ε := by
  have hΩ:MeasurableSet (actualOriginBall d):=by rw [actual_originBall_eq_radiusBall];exact actual_radiusBall_measurable _ _
  have hAE:plateZeroExtend hF =ᵐ[volume.restrict (actualRadiusBall d R)] F :=
    ae_mono (Measure.restrict_mono (radiusBall_subset_origin hR) le_rfl) (plateZeroExtend_ae hΩ hF)
  have E:(∫x in actualRadiusBall d R,(f x-F x)^2)=
      ∫x in actualRadiusBall d R,(f x-plateZeroExtend hF x)^2:=by
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    rw [hx]
  rw [E]
  exact (setIntegral_le_integral ((hf.sub (plateZeroExtend_memLp hΩ hF)).integrable_sq)
    (Eventually.of_forall (fun x=>sq_nonneg _))).trans hErr

/-- For a literal L² field and its literal weak L² partial derivatives,
one common smooth mollification approximates the field and all partials
in actual squared Lebesgue integral on every strictly inner ball. -/
theorem plate_weak_ball_smooth_approximation {d:ℕ}(hd:2≤d)
    {R ε:ℝ}(hR:0<R)(hR1:R<1)(hε:0<ε)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j)):
    ∃f:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 f ∧
      (∫x in actualRadiusBall d R,(f x-F x)^2)≤ε ∧
      ∀j,(∫x in actualRadiusBall d R,(platePartial f j x-G j x)^2)≤ε := by
  letI:NeZero d:=⟨by omega⟩
  let Ω:=actualOriginBall d
  have hΩ:MeasurableSet Ω:=by rw [show Ω=actualRadiusBall d 1 from actual_originBall_eq_radiusBall _];exact actual_radiusBall_measurable _ _
  obtain ⟨δF,hδF,hApproxF⟩:=actual_plate_global_L2_approximate_identity volume (plateZeroExtend hF)
    (plateZeroExtend_memLp hΩ hF) (plateZeroExtend_measurable hΩ hF) hε
  have Ex(j:Fin d):∃δ:ℝ,0<δ ∧ ∀φ:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∀y,0≤φ y)→(∫y,φ y)=1→(∀y,δ≤‖y‖→φ y=0)→
      MemLp (plateScalarConvolution volume (plateZeroExtend (hG j)) φ) 2 volume ∧
      (∫x,(plateScalarConvolution volume (plateZeroExtend (hG j)) φ x-plateZeroExtend (hG j) x)^2)≤ε :=
    actual_plate_global_L2_approximate_identity volume (plateZeroExtend (hG j))
      (plateZeroExtend_memLp hΩ (hG j)) (plateZeroExtend_measurable hΩ (hG j)) hε
  choose δG hδG hApproxG using Ex
  let δGmin:=Finset.univ.inf' Finset.univ_nonempty δG
  let δGap:=(1-R)/(2*((d:ℝ)+1))
  have hδGap:0<δGap:=by dsimp [δGap];exact div_pos (sub_pos.mpr hR1) (by positivity)
  have hδGmin:0<δGmin:=(Finset.lt_inf'_iff _).2 (fun j _=>hδG j)
  let δ:=min δF (min δGmin δGap)
  have hδ:0<δ:=lt_min hδF (lt_min hδGmin hδGap)
  have hδFle:δ≤δF:=min_le_left _ _
  have hδGle(j:Fin d):δ≤δG j:=(min_le_right _ _).trans ((min_le_left _ _).trans
    (Finset.inf'_le δG (Finset.mem_univ j)))
  have hδGaple:δ≤δGap:=(min_le_right _ _).trans (min_le_right _ _)
  have hgap:R+((d:ℝ)+1)*δ<1:=by
    have H:=mul_le_mul_of_nonneg_left hδGaple (show 0≤(d:ℝ)+1 by positivity)
    have E:((d:ℝ)+1)*δGap=(1-R)/2:=by
      unfold δGap;field_simp
    rw [E] at H
    linarith
  obtain ⟨φ,hφ,hφS,hPos,hMass,hSupp⟩:=plate_normalized_mollifier (d:=d) hδ
  let f:=plateScalarConvolution volume (plateZeroExtend hF) φ
  have hFapprox:=hApproxF φ hφ hφS hPos hMass (fun y hy=>hSupp y (hδFle.trans hy))
  have hf:ContDiff ℝ 1 f:=
    (plate_local_weak_convolution hgap ⟨0,by omega⟩ F (G ⟨0,by omega⟩) hF (hG _) (hW _) φ hφ hφS hSupp).1
  refine ⟨f,hf,plate_restrict_error hR1.le hF hFapprox.1 hFapprox.2,?_⟩
  intro j
  let g:=plateScalarConvolution volume (plateZeroExtend (hG j)) φ
  have hgapprox:=hApproxG j φ hφ hφS hPos hMass (fun y hy=>hSupp y ((hδGle j).trans hy))
  have hLocal:= (plate_local_weak_convolution hgap j F (G j) hF (hG j) (hW j) φ hφ hφS hSupp).2
  have E:(∫x in actualRadiusBall d R,(platePartial f j x-G j x)^2)=
      ∫x in actualRadiusBall d R,(g x-G j x)^2:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_radiusBall_measurable d R)] with x hx
    rw [hLocal x hx]
  rw [E]
  exact plate_restrict_error hR1.le (hG j) hgapprox.1 hgapprox.2

#print axioms plate_weak_ball_smooth_approximation
end
end ChasmanFreePlate
