import BGKLocalChart

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology

def phasePeriod (J : ℝ → ℝ) (k a : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(2*Real.pi), J (a*Real.cos t)/k

theorem clockJ_zero {H : ℝ → ℝ} {k r : ℝ} (hk : 0<k) (hr : 0<r)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0)
    (e : ℝ ≃o ℝ) (he0 : e 0=0)
    (he : ∀ x ∈ Icc (-r) r, e x=energyCoord H k x)
    (J : ℝ → ℝ) (hj : ∀ z, HasDerivAt e.symm (J z) z) : J 0=1 := by
  have E : (e : ℝ → ℝ) =ᶠ[𝓝 (0:ℝ)] energyCoord H k := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with x hx
    exact he x ⟨hx.1.le,hx.2.le⟩
  have hE := (energyCoord_zero hk hc h0 hd).congr_of_eventuallyEq E
  have q : e.symm 0=0 := by simpa only [he0] using e.symm_apply_apply (0:ℝ)
  have D := hE.comp_of_eq 0 (hj 0) q.symm
  have D' : HasDerivAt (fun x : ℝ => x) (J 0) 0 := by
    simpa only [Function.comp_def,e.apply_symm_apply,one_mul] using D
  exact D'.unique (hasDerivAt_id _)

theorem phasePeriod_tendsto {J : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (hJ : Continuous J) (h0 : J 0=1) :
    Tendsto (phasePeriod J k) (𝓝 0) (𝓝 (2*Real.pi/k)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε*k/(4*Real.pi)
  have hδ : 0<δ := div_pos (mul_pos hε hk) (by linarith [Real.pi_pos])
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp hJ.continuousAt δ hδ
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with a ha
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ha
  have hb (t : ℝ) : |J (a*Real.cos t)-1| ≤ δ := by
    have hcos := abs_le.2 ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩
    have T := H (x:=a*Real.cos t) (by
      rw [dist_zero_right,Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) hcos).trans_lt ha)
    rw [h0,Real.dist_eq] at T
    exact T.le
  have CL : Continuous (fun t => J (a*Real.cos t)/k-1/k) := by fun_prop
  have HH : (∫ t in (0:ℝ)..(2*Real.pi), J (a*Real.cos t)/k-1/k) =
      phasePeriod J k a - 2*Real.pi/k := by
    rw [intervalIntegral.integral_sub (by exact (show Continuous (fun t : ℝ => J (a*Real.cos t)/k) by fun_prop).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [phasePeriod,sub_zero,smul_eq_mul]
    ring
  rw [Real.dist_eq,←HH]
  have Z : ‖∫ t in (0:ℝ)..(2*Real.pi), J (a*Real.cos t)/k-1/k‖ ≤
      (δ/k)*(2*Real.pi-0) := by
    rw [←abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ 2*Real.pi-0)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hk]
    exact div_le_div_of_nonneg_right (hb t) hk.le
  rw [Real.norm_eq_abs] at Z
  apply Z.trans_lt
  dsimp [δ]
  have K : ε*k/(4*Real.pi)/k*(2*Real.pi-0)=ε/2 := by
    have := Real.pi_ne_zero
    field_simp
    <;> ring
  linarith only [hε,K]
end BGKEnergyOrbit
