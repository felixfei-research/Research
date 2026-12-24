/-
From the actual shifted-fibre velocity limits to a one-sided physical
Fréchet limit, and from that limit to the radial derivative and C¹ gluing.
-/
import FroehlichMassEdgeActualRadialC1Gluing
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Set Filter
open scoped Topology InnerProductSpace

noncomputable section
namespace FroehlichMassEdgeTangency

theorem actual_fréchet_limit_from_attained_velocity_tests
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℕ → H) (P v : ℕ → Momentum) (Pstar : Momentum) (E : ℕ → ℝ)
    (F : Momentum → ℝ) (Estar M : ℝ)
    (hP : Tendsto P atTop (𝓝 Pstar)) (hE : Tendsto E atTop (𝓝 Estar))
    (hv : ∀ᶠ j in atTop, ‖v j‖ ≤ M)
    (hWeak : ∀ z : H, Tendsto (fun j => ⟪z,u j⟫_ℂ) atTop (𝓝 0))
    (hSpectral : ∀ s : Momentum, ∀ η > 0, ∃ m : ℕ, ∃ w : Fin m → H, ∃ C : ℝ,
      ∀ᶠ j in atTop,
        Estar-η-C*‖finiteProjection w (u j)‖^2 ≤ shiftedFormValue (E j) Pstar (P j) (v j) s)
    (hHF : ∀ j, fderiv ℝ F (P j) = innerSL ℝ (v j)) :
    Tendsto (fun j => fderiv ℝ F (P j)) atTop (𝓝 0) := by
  have h := actual_shifted_fibre_velocities_tend_zero atTop u P v Pstar E Estar M hP hE hv hWeak hSpectral
  have h' := ((innerSL ℝ (E := Momentum)).continuous.tendsto (0:Momentum)).comp h
  simpa only [Function.comp_apply,map_zero,hHF] using h'

theorem edge_within_derivative_limit_of_all_sequences (F : Momentum → ℝ)
    (p : ℝ) (X : Momentum)
    (hSeq : ∀ P : ℕ → Momentum, (∀ j, P j ∈ Metric.ball 0 p) →
      Tendsto P atTop (𝓝 X) → Tendsto (fun j => fderiv ℝ F (P j)) atTop (𝓝 0)) :
    Tendsto (fderiv ℝ F) (𝓝[Metric.ball 0 p] X) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.2
  by_contra h
  push_neg at h
  obtain ⟨ε,hε,hBad⟩ := h
  have hD (j : ℕ) : 0 < (1:ℝ)/((j:ℝ)+1) := by positivity
  choose P hPmem hPdist hPbad using (fun j : ℕ => hBad _ (hD j))
  have hLarge : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨N,hN⟩ := exists_nat_gt a
    refine (eventually_ge_atTop N).mono fun j hj => ?_
    have hj' : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    linarith
  have hZero := hLarge.const_div_atTop (1:ℝ)
  have hP : Tendsto P atTop (𝓝 X) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    exact ((tendsto_order.1 hZero).2 δ hδ).mono fun j hj => (hPdist j).trans hj
  have hLim := Metric.tendsto_nhds.1 (hSeq P hPmem hP) ε hε
  obtain ⟨j,hj⟩ := hLim.exists
  exact (not_lt_of_ge (hPbad j)) hj

private theorem positive_ray_radial_derivative (f : ℝ → ℝ) (p : ℝ)
    (e : Momentum) (he : ‖e‖ = 1)
    (hInner : ContDiffOn ℝ 1 (fun x : Momentum => f ‖x‖) (Metric.ball 0 p))
    (r : ℝ) (hr₁ : 0 < r) (hr₂ : r < p) :
    HasDerivAt f (fderiv ℝ (fun x : Momentum => f ‖x‖) (r • e) e) r := by
  let F : Momentum → ℝ := fun x => f ‖x‖
  let L : ℝ →L[ℝ] Momentum := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hn (s : ℝ) (hs : 0 < s) : ‖s • e‖ = s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,he,mul_one]
  have hP : r • e ∈ Metric.ball 0 p := by
    simpa only [Metric.mem_ball,dist_zero_right,hn r hr₁] using hr₂
  have hAt : DifferentiableAt ℝ F (r • e) :=
    ((hInner _ hP).contDiffAt (Metric.isOpen_ball.mem_nhds hP)).differentiableAt (by decide)
  have hChain : HasFDerivAt (F ∘ L) ((fderiv ℝ F (r • e)).comp L) r :=
    hAt.hasFDerivAt.comp r L.hasFDerivAt
  have hPos : ∀ᶠ s : ℝ in 𝓝 r, 0 < s := Ioi_mem_nhds hr₁
  have hEq : f =ᶠ[𝓝 r] F ∘ L :=
    hPos.mono fun s hs => by
      change f s = f ‖s • e‖
      rw [hn s hs]
  have hD := hChain.hasDerivAt.congr_of_eventuallyEq hEq
  change HasDerivAt f (fderiv ℝ F (r • e) ((1:ℝ) • e)) r at hD
  simpa only [one_smul] using hD

theorem actual_radial_slope_limit_from_momentum_derivative (f : ℝ → ℝ)
    (p : ℝ) (hp : 0 < p) (e : Momentum) (he : ‖e‖ = 1)
    (hInner : ContDiffOn ℝ 1 (fun x : Momentum => f ‖x‖) (Metric.ball 0 p))
    (hEdge : Tendsto (fderiv ℝ (fun x : Momentum => f ‖x‖))
      (𝓝[Metric.ball 0 p] (p • e)) (𝓝 0)) :
    Tendsto (deriv f) (𝓝[<] p) (𝓝 0) := by
  let F : Momentum → ℝ := fun x => f ‖x‖
  have hn (r : ℝ) (hr : 0 < r) : ‖r • e‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one]
  have hP : Tendsto (fun r : ℝ => r • e) (𝓝[<] p) (𝓝[Metric.ball 0 p] (p • e)) := by
    refine Metric.tendsto_nhdsWithin_nhdsWithin.2 fun ε hε => ?_
    refine ⟨min (p/2) ε,lt_min_iff.2 ⟨by linarith,hε⟩,?_⟩
    intro r hr hd
    have hr' : r < p := hr
    have hd1 := hd.trans_le (min_le_left (p/2) ε)
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 hr')] at hd1
    have hpos : 0 < r := by linarith
    constructor
    · simpa only [Metric.mem_ball,dist_zero_right,hn r hpos] using hr'
    · have heq : dist (r • e) (p • e) = dist r p := by
        rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,Real.dist_eq]
      rw [heq]
      exact hd.trans_le (min_le_right (p/2) ε)
  have hPath := hEdge.comp hP
  have hEval : Tendsto (fun r : ℝ => fderiv ℝ F (r • e) e) (𝓝[<] p) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    refine ((Metric.tendsto_nhds.1 hPath) ε hε).mono fun r hr => ?_
    rw [dist_zero_right] at hr ⊢
    exact ((fderiv ℝ F (r • e)).le_opNorm e).trans_lt (by simpa only [he,mul_one] using hr)
  have hPos : ∀ᶠ r in 𝓝[<] p, r ∈ Ioi (0:ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds hp)
  exact hEval.congr' (by
    filter_upwards [hPos,eventually_mem_nhdsWithin] with r hr₁ hr₂
    exact (positive_ray_radial_derivative f p e he hInner r hr₁ hr₂).deriv.symm)

theorem actual_physical_radial_global_C1_from_inner_limit (f : ℝ → ℝ) (p : ℝ)
    (hp : 0 < p) (hCont : Continuous f) (hSat : ∀ r, p ≤ r → f r = f p)
    (hInner : ContDiffOn ℝ 1 (fun x : Momentum => f ‖x‖) (Metric.ball 0 p))
    (hEdge : ∀ P : Momentum, ‖P‖ = p →
      Tendsto (fderiv ℝ (fun x : Momentum => f ‖x‖)) (𝓝[Metric.ball 0 p] P) (𝓝 0)) :
    ContDiff ℝ 1 (fun x : Momentum => f ‖x‖) ∧
      (fun r => f p-f r) =o[𝓝[<] p] fun r => p-r := by
  let e : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_single]
  have hNorm : ‖p • e‖ = p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,he,mul_one]
  have hSlope := actual_radial_slope_limit_from_momentum_derivative f p hp e he hInner
    (hEdge (p • e) hNorm)
  have hIn (r : ℝ) (hr₁ : 0 < r) (hr₂ : r < p) : DifferentiableAt ℝ f r :=
    (positive_ray_radial_derivative f p e he hInner r hr₁ hr₂).differentiableAt
  exact ⟨actual_radial_dispersion_global_C1 f p hp hCont hIn hSat hSlope hInner hEdge,
    actual_radial_deficit_little_o f p hp hCont hIn hSat hSlope⟩

end FroehlichMassEdgeTangency

#print axioms FroehlichMassEdgeTangency.actual_fréchet_limit_from_attained_velocity_tests
#print axioms FroehlichMassEdgeTangency.edge_within_derivative_limit_of_all_sequences
#print axioms FroehlichMassEdgeTangency.actual_physical_radial_global_C1_from_inner_limit
