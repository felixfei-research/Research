import SemidiskBoundaryDistance
import SemidiskRadialScaling
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem bounded_compl_nonempty {Ω:Set Point} (hb:Bornology.IsBounded Ω) : Ωᶜ.Nonempty := by
  obtain ⟨r,hr⟩:=hb.subset_closedBall (0:Point)
  refine ⟨(|r|+1,0),?_⟩
  intro H
  have h:=hr H
  rw [mem_closedBall,dist_zero_right,Prod.norm_def] at h
  have H1:|(|r|+1)|≤r:=by simpa using (le_max_left ‖(|r|+1:ℝ)‖ ‖(0:ℝ)‖).trans h
  rw [abs_of_nonneg (by positivity)] at H1
  linarith [le_abs_self r]

theorem interior_local_linear_bound {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ C:ℝ,0≤C ∧ ∀ x∈Ω,∃ R:ℝ,0<R ∧ groundFrequency Ω*R≤1 ∧ closedBall x (4*R)⊆Ω ∧
      ∀ y∈closedBall x R,interiorRep u y≤C*R := by
  obtain ⟨B,hB,hDist⟩:=interiorRep_distance_bound ho hb hn hconv u hu
  let R0:=groundMeanRadius Ω
  have hR0:0<R0:=groundMeanRadius_pos Ω
  let C:=9*B+groundMollBound Ω/R0
  have hC:0≤C:=by dsimp [C];exact add_nonneg (by positivity) (div_nonneg (groundMollBound_nonneg _) hR0.le)
  refine ⟨C,hC,fun x hx=>?_⟩
  have hc:=bounded_compl_nonempty hb
  let δ:=infDist x Ωᶜ
  have hδ:0<δ := (ho.isClosed_compl.notMem_iff_infDist_pos hc).mp (by simpa)
  let R:=min (δ/8) R0
  have hR:0<R:=lt_min (by positivity) hR0
  have h1:R≤δ/8:=min_le_left _ _
  have h2:R≤R0:=min_le_right _ _
  refine ⟨R,hR,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (groundMeanRadius_small Ω)
  · intro y hy
    have hh:dist x y<δ := by rw [mem_closedBall,dist_comm] at hy;linarith
    simpa using notMem_of_dist_lt_infDist hh
  · intro y hy
    by_cases h:δ/8≤R0
    · have hRδ:R=δ/8:=min_eq_left h
      obtain ⟨p,hp,hpD⟩:=ho.isClosed_compl.exists_infDist_eq_dist hc x
      have hdy:dist y p≤9*R := by
        rw [mem_closedBall] at hy
        exact (dist_triangle y x p).trans (by change δ=dist x p at hpD;linarith)
      calc interiorRep u y≤B*dist y p:=hDist y p hp
        _≤B*(9*R):=mul_le_mul_of_nonneg_left hdy hB.le
        _≤C*R:=by
          have hh:0≤groundMollBound Ω/R0:=div_nonneg (groundMollBound_nonneg _) hR0.le
          dsimp [C];nlinarith [mul_nonneg hh hR.le]
    · have hRδ:R=R0:=min_eq_right (le_of_not_ge h)
      have H:=interiorRep_uniform ho hb hn u hu y
      apply H.2.trans
      rw [hRδ]
      dsimp [C]
      have hi:groundMollBound Ω/R0*R0=groundMollBound Ω:=div_mul_cancel₀ _ hR0.ne'
      nlinarith [mul_nonneg hB.le hR0.le]

theorem gradient_readout_bound {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) {x:Point} {R C:ℝ} (hR:0<R) (hC:0≤C)
    (hsmall:groundFrequency Ω*R≤1) (hB:closedBall x (4*R)⊆Ω)
    (hLoc:∀ y∈closedBall x R,interiorRep u y≤C*R) (v:Point) :
    |fderiv ℝ (interiorRep u) x v|≤(2*C/radialMass 1)*(∫ z,|fderiv ℝ (radialKernel 1) z v|) := by
  let k:=groundFrequency Ω
  let c:=radialFactor k R
  have hc:0<c:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  let f:=smoothConvolution (radialKernel R) (mass Ω u)
  have hf:ContDiff ℝ ∞ f:=smoothConvolution_smooth (radialKernel_smooth R) (radialKernel_compact hR) ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))
  have he:interiorRep u=ᶠ[𝓝 x] (fun z=>c⁻¹*f z) := by
    filter_upwards [Metric.ball_mem_nhds x hR] with y hy
    have hY:closedBall y (2*R)⊆Ω := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      exact (dist_triangle z y x).trans (by linarith)
    rw [interiorRep_local_mean ho hb hn u hu y hR hsmall hY]
    change f y/c=c⁻¹*f y
    ring
  have h1: fderiv ℝ (interiorRep u) x v=c⁻¹*(∫ y,mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v) := by
    rw [he.fderiv_eq,fderiv_const_mul (hf.differentiable (by simp)).differentiableAt]
    change c⁻¹*fderiv ℝ f x v=_
    rw [smoothConvolution_partial (radialKernel_smooth R) (radialKernel_compact hR) ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))]
  have hD:ContDiff ℝ ∞ (fun z=>fderiv ℝ (radialKernel R) z v):=
    ((radialKernel_smooth R).fderiv_right (by simp)).clm_apply contDiff_const
  have hInt:Integrable (fun y=>fderiv ℝ (radialKernel R) (x-y) v):=
    (reflect_test_smooth hD x).continuous.integrable_of_hasCompactSupport (reflect_test_support (radial_partial_compact hR v) x)
  have hInt':Integrable (fun y=>mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v):=
    (Lp.memLp (mass Ω u)).integrable_mul (q:=2) ((reflect_test_smooth hD x).continuous.memLp_of_hasCompactSupport (reflect_test_support (radial_partial_compact hR v) x))
  have hBound:(∫ y,|mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v|)≤
      ∫ y,C*R*|fderiv ℝ (radialKernel R) (x-y) v| := by
    apply integral_mono_ae hInt'.norm (hInt.norm.const_mul (C*R))
    filter_upwards [interiorRep_ae ho hb hn u hu] with y hy
    rw [←hy,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (interiorRep_uniform ho hb hn u hu y).1]
    by_cases h:y∈closedBall x R
    · exact mul_le_mul_of_nonneg_right (hLoc y h) (abs_nonneg _)
    · have hh:fderiv ℝ (radialKernel R) (x-y) v=0 := by
        by_contra H
        have hh:=radial_partial_tsupport hR v (subset_tsupport _ H)
        rw [mem_closedBall,dist_zero_right] at hh
        exact h (by rw [mem_closedBall,dist_comm,dist_eq_norm];exact hh)
      rw [hh,abs_zero,mul_zero,mul_zero]
  have hB2:|∫ y,mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v|≤C*R^2*(∫ z,|fderiv ℝ (radialKernel 1) z v|) := by
    have H:|∫ y,mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v|≤∫ y,|mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y:Point=>mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v)
    apply H.trans (hBound.trans_eq ?_)
    rw [integral_const_mul,integral_sub_left_eq_self (fun z=>|fderiv ℝ (radialKernel R) z v|) volume x,radial_partial_integral_scale hR]
    ring
  have hFactor:R^2*radialMass 1/2≤c := by
    rw [←radialMass_scale hR]
    exact radialFactor_lower (Real.sqrt_nonneg _) hR hsmall
  have hP:0<radialMass 1:=radialMass_pos (by norm_num)
  have hI:0≤∫ z,|fderiv ℝ (radialKernel 1) z v| := integral_nonneg (fun z=>abs_nonneg _)
  rw [h1,abs_mul,abs_of_nonneg (inv_nonneg.mpr hc.le)]
  calc c⁻¹*|∫ y,mass Ω u y*fderiv ℝ (radialKernel R) (x-y) v|≤
    c⁻¹*(C*R^2*(∫ z,|fderiv ℝ (radialKernel 1) z v|)) := mul_le_mul_of_nonneg_left hB2 (inv_nonneg.mpr hc.le)
    _≤_ := by
      rw [←div_eq_inv_mul]
      apply (div_le_iff₀ hc).mpr
      have hQ:0≤2*C/radialMass 1*(∫ z,|fderiv ℝ (radialKernel 1) z v|):=by positivity
      have H:=mul_le_mul_of_nonneg_left hFactor hQ
      convert H using 1
      field_simp [hP.ne']

#print axioms interior_local_linear_bound
#print axioms gradient_readout_bound
end SemidiskPhysical
