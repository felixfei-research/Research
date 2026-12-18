import WassersteinHermiteDualDraft
import WassersteinHermiteLocalCurlDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem dir_zero_outside_tsupport (χ : E → ℝ) {x : E}
    (hx : x ∉ tsupport χ) (v : E) : dir χ v x=0 := by
  unfold dir
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

theorem dual_C1_at_ne (p : ℝ) {V : E → E} {x : E}
    (hV : ContDiffAt ℝ 1 V x) (h : V x≠0) :
    ContDiffAt ℝ 1 (dualField p V) x := by
  have ht := ((ContDiffAt.norm_sq (𝕜:=ℝ) hV).rpow_const_of_ne (p:=(p-2)/2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul hV
  convert ht using 1
  funext y
  change ‖V y‖^(p-2) • V y = (‖V y‖^2)^((p-2)/2) • V y
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

set_option maxHeartbeats 1500000 in
theorem dual_curl_at_nonzero_of_min (p : ℝ) (hp : 2≤p) (ρ : E → ℝ≥0)
    (hρ : Continuous ρ) (hρp : ∀ x, 0<ρ x)
    (V : E → E) (hV : ContDiff ℝ 1 V)
    (hlocal : IsLocallyFiniteMeasure (ν.withDensity fun x=>ρ x))
    (hInt : Integrable (fun x=>‖V x‖^p) (ν.withDensity fun x=>ρ x))
    (hmin : ∀ W : E → E, Continuous W → HasCompactSupport W →
      ZeroWeightedDivergence (ν.withDensity fun x=>ρ x) W →
      momentAction p (ν.withDensity fun x=>ρ x) V ≤
        momentAction p (ν.withDensity fun x=>ρ x) (V+W))
    (x u v : E) (hne : V x≠0) :
    inner ℝ (fderiv ℝ (dualField p V) x u) v =
      inner ℝ (fderiv ℝ (dualField p V) x v) u := by
  let μ := ν.withDensity (fun y=>ρ y)
  letI : IsLocallyFiniteMeasure μ := hlocal
  let C := dualField p V
  have hW (χ : E → ℝ) (hχ : SmoothTest χ) :
      (∫ y, inner ℝ (C y) u * dir χ v y - inner ℝ (C y) v * dir χ u y ∂ν)=0 := by
    let W := rotateGradient ρ χ u v
    have hcont := rotateGradient_continuous ρ hρ hρp hχ u v
    have hK := rotateGradient_compact_support ρ hχ u v
    have hdiv := rotateGradient_zero_weighted_divergence ν ρ hρ hρp hχ u v
    have hstat := compact_variation_stationary p hp μ V W hV.continuous hcont hK hInt (fun t => by
      have ht : ZeroWeightedDivergence μ (t • W) := by
        intro φ hφ
        simp only [Pi.smul_apply,map_smul,smul_eq_mul,integral_const_mul]
        have hz : (∫ a, fderiv ℝ φ a (W a) ∂μ)=0 := hdiv φ hφ
        rw [hz,mul_zero]
      exact hmin (t • W) (hcont.const_smul t) hK.smul_left ht)
    unfold μ at hstat
    rw [integral_withDensity_eq_integral_smul hρ.measurable] at hstat
    convert hstat using 2
    funext y
    change inner ℝ (C y) u * dir χ v y - inner ℝ (C y) v * dir χ u y =
      (ρ y : ℝ)*inner ℝ (C y) (W y)
    simp only [W,rotateGradient,inner_sub_right,real_inner_smul_right]
    rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (hρp y).ne'),one_mul]
    ring
  have hN : {y : E | V y ≠ 0} ∈ 𝓝 x :=
    (isOpen_ne_fun hV.continuous continuous_const).mem_nhds hne
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hN
  let κ : ContDiffBump x := ⟨R/4,R/2,by positivity,by linarith⟩
  let D : E → E := (κ : E → ℝ) • C
  have hD : ContDiff ℝ 1 D := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ closedBall x κ.rOut
    · have hny : V y ≠ 0 := hball (closedBall_subset_ball (by dsimp [κ]; linarith) hy)
      exact κ.contDiffAt.smul (dual_C1_at_ne p hV.contDiffAt hny)
    · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have hz' : κ.rOut≤dist z x := le_of_lt (by simpa only [mem_compl_iff,mem_closedBall,not_le] using hz)
      simp [D,κ.zero_of_le_dist hz']
  have hDloc : D =ᶠ[𝓝 x] C := (κ.eventuallyEq_one).mono (fun y hy => by
    change κ y=1 at hy
    simp [D,hy])
  let a : E → ℝ := fun y=>inner ℝ (D y) u
  let b : E → ℝ := fun y=>inner ℝ (D y) v
  have ha : ContDiff ℝ 1 a := hD.inner ℝ contDiff_const
  have hb : ContDiff ℝ 1 b := hD.inner ℝ contDiff_const
  have hh := curl_zero_of_local_rotated_tests ν a b ha hb u v x κ.rIn κ.rIn_pos
    (fun χ hχ hχsub => by
      convert hW χ hχ using 2
      funext y
      by_cases hy : y∈tsupport χ
      · have hy' : κ y=1 := κ.one_of_mem_closedBall (ball_subset_closedBall (hχsub hy))
        simp [a,b,D,hy']
      · simp [dir_zero_outside_tsupport χ hy])
  have hCX := dual_C1_at_ne p hV.contDiffAt hne
  have hxc (w z : E) : dir (fun y=>inner ℝ (D y) w) z x =
      inner ℝ (fderiv ℝ C x z) w := by
    have he : (fun y=>inner ℝ (D y) w) =ᶠ[𝓝 x] (fun y=>inner ℝ (C y) w) :=
      hDloc.mono (fun y hy=>congrArg (fun a=>inner ℝ a w) hy)
    have hd := (((hCX.differentiableAt (by norm_num)).hasFDerivAt.inner ℝ
      (hasFDerivAt_const w x)).congr_of_eventuallyEq he)
    unfold dir
    rw [hd.fderiv]
    simp [C]
  change dir (fun y=>inner ℝ (D y) u) v x = dir (fun y=>inner ℝ (D y) v) u x at hh
  rw [hxc,hxc] at hh
  exact hh.symm

#print axioms dual_curl_at_nonzero_of_min
end WassersteinHermite
