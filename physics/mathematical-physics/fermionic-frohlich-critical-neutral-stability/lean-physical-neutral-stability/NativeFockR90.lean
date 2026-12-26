import NativeFockR89

/-! Genuine integral of a compact Lipschitz directional derivative is
zero by dominated difference quotients and translation invariance,
including seams at which the pointwise derivative may fail. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

section Generic
variable {U:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
variable (μ:Measure U) [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant]

theorem compact_lipschitz_directional_IBP (F d:U→ℝ)(v:U)(L:ℝ≥0)
    (hF:LipschitzWith L F)(hc:HasCompactSupport F)
    (hd:∀ᵐ x ∂μ,HasDerivAt (fun t:ℝ=>F (x+t•v)) (d x) 0) :
    Integrable d μ ∧ (∫ x,d x ∂μ)=0 := by
  let Q:=fun (t:ℝ)(x:U)=>t⁻¹*(F (x+t•v)-F x)
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0:U)
  let K:=closedBall (0:U) (R+‖v‖)
  let B:U→ℝ:=K.indicator (fun _=>(L:ℝ)*‖v‖)
  have hB:Integrable B μ := by
    rw [show B=K.indicator (fun _=>(L:ℝ)*‖v‖) from rfl,integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0:U) (R+‖v‖)).measure_ne_top
  have hQ(t:ℝ):AEStronglyMeasurable (Q t) μ := by
    exact (continuous_const.mul ((hF.continuous.comp (continuous_id.add continuous_const)).sub
      hF.continuous)).aestronglyMeasurable
  have hdom : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ x,‖Q t x‖≤B x := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    intro x
    by_cases hx:x∈K
    · rw [show B x=(L:ℝ)*‖v‖ from indicator_of_mem hx _]
      have hh:=hF.norm_sub_le (x+t•v) x
      simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1.le] at hh
      calc
        ‖Q t x‖=t⁻¹*‖F (x+t•v)-F x‖ := by simp [Q,norm_mul,abs_of_nonneg ht.1.le]
        _ ≤ t⁻¹*((L:ℝ)*(t*‖v‖)) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.1.le)
        _ = (L:ℝ)*‖v‖ := by field_simp [ht.1.ne']
    · have hx' : R+‖v‖ < ‖x‖ := by
        simpa [K,mem_closedBall,dist_zero_right] using
          lt_of_not_ge (show ¬‖x‖≤R+‖v‖ from by simpa [K,mem_closedBall,dist_zero_right] using hx)
      have htNorm : ‖t•v‖≤‖v‖:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1.le]
        simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      have htri : ‖x‖≤‖x+t•v‖+‖t•v‖:=by simpa using norm_sub_le (x+t•v) (t•v)
      have hOut : x+t•v∉tsupport F := by
        intro hh
        have hh':=hR hh
        rw [mem_closedBall,dist_zero_right] at hh'
        linarith
      have hOut0 : x∉tsupport F := by
        intro hh
        have hh':=hR hh
        rw [mem_closedBall,dist_zero_right] at hh'
        linarith [norm_nonneg v]
      have hz:F (x+t•v)=0 := by
        by_contra hh
        exact hOut (subset_tsupport _ hh)
      have hz0:F x=0 := by
        by_contra hh
        exact hOut0 (subset_tsupport _ hh)
      rw [show B x=0 from indicator_of_notMem hx _]
      simp [Q,hz,hz0]
  have hlim:∀ᵐ x ∂μ,Tendsto (fun t=>Q t x) (𝓝[>] (0:ℝ)) (𝓝 (d x)) := by
    filter_upwards [hd] with x hx
    simpa [Q] using hx.tendsto_slope_zero_right
  have hdmeas := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hQ hlim
  have hdb:∀ᵐ x ∂μ,‖d x‖≤B x := by
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (hdom.mono (fun t ht=>ht x))
  have hdI:=hB.mono' hdmeas hdb
  have H:=tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hQ)
    (hdom.mono (fun t ht=>Eventually.of_forall ht)) hB hlim
  have hFI:=hF.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have he:∀ t:ℝ,(∫ x,Q t x ∂μ)=0:=by
    intro t
    unfold Q
    rw [integral_const_mul,integral_sub (hFI.comp_add_right (t•v)) hFI]
    have hh:(∫ x,F (x+t•v) ∂μ)=(∫ x,F x ∂μ):=by
      simpa [sub_neg_eq_add] using integral_sub_right_eq_self (μ:=μ) F (-(t•v))
    rw [hh,sub_self,mul_zero]
  have h0:Tendsto (fun t:ℝ=>∫ x,Q t x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simp_rw [he]
    exact tendsto_const_nhds
  exact ⟨hdI,tendsto_nhds_unique H h0⟩

end Generic
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- The exact short moment coincides, on the regular configurations,
with the original moving physical smearing on a neighborhood of each
active direction; its global extension includes collision points. -/
theorem actual_short_moment_deriv_ae (φ:(ι→PhysSpace)×PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ)
    (hc:HasCompactSupport φ)(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι)(l:Fin 3) :
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,
      let r:=actualRadiusPath X i i (physBasis l) c0 α
      let F:=fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)
      HasDerivAt (fun t:ℝ=>actualShortMoment φ c0 α i l (X+t•electronicDirection i (physBasis l)))
        (deriv F 0) 0 := by
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX
  dsimp only
  obtain ⟨ε,hε,h⟩:=actual_radius_path_differentiable_near_regular X hX.1 c0 α hX.2.1 hX.2.2 i i (physBasis l)
  let r:=actualRadiusPath X i i (physBasis l) c0 α
  have hR:=actual_short_frame_radius_pos X hX.1 c0 α hc0 hα i
  have hr0:=actual_radius_path_zero X i i (physBasis l) c0 α
  have H:=actual_joint_short_affine_pairing l φ hφ hc X (electronicDirection i (physBasis l)) (X i) (physBasis l)
      r (deriv r) ε (‖physBasis l‖/4) hε (by positivity) (fun t ht=>(h t ht).1) (fun t ht=>(h t ht).2)
      (by simpa [r,hr0] using hR)
  have he : (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l)
      (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)) =
      (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l)
        (X i+t•physBasis l) y*φ (X+t•electronicDirection i (physBasis l),y)) := by
    funext t
    simp_rw [show particleCoordinateMove X i (physBasis l) t i=X i+t•physBasis l by simp [particleCoordinateMove],
      actual_particle_move_line]
  change HasDerivAt _ (deriv (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l)
      (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)) 0) _
  rw [he,H.deriv]
  apply H.congr_of_eventuallyEq
  have hp:∀ᶠ t in 𝓝 (0:ℝ),0<r t:=(h 0 (mem_ball_self hε)).1.continuousAt
      (lt_mem_nhds (show 0<r 0 by simpa [r,hr0] using hR))
  filter_upwards [hp] with t ht
  rw [actual_short_scaled_pair_integral _ ht]
  have hrEq : physicalRadius c0 α i (X+t•electronicDirection i (physBasis l))=r t := by
    rw [←actual_particle_move_line]; rfl
  have hxEq : (X+t•electronicDirection i (physBasis l)) i=X i+t•physBasis l := by
    simp [electronicDirection]
  simp only [actualShortMoment,hrEq,hxEq]

end NeutralFrohlichFock
