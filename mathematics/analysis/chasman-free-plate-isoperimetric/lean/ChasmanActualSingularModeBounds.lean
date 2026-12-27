import ChasmanRadialDivergenceRegularity

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 850000

/-- Literal normalized entire series has unit first derivative at zero,
so is uniformly comparable to r on a whole punctured neighborhood. -/
theorem plate_actual_ground_mode_linear_near_zero (d:ℕ)(z:ℝ):
    ∃ δ:ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r:ℝ, 0 < r → r < δ → r/2 ≤ plateActualGroundMode d z r ∧ plateActualGroundMode d z r ≤ 2*r:=by
  let g:=plateActualGroundMode d z
  have H:HasDerivAt g 1 0:=by
    have E:=plate_ground_mode_hasDeriv (d:=d) z 0
    rw [actual_mode_d_zero] at E
    exact E
  have h0:g 0=0:=actual_mode_zero _ _ _
  have hLim:=hasDerivAt_iff_tendsto_slope.mp H
  have hE:=Metric.tendsto_nhds.mp hLim (1/2) (by norm_num)
  rw [eventually_nhdsWithin_iff] at hE
  obtain ⟨ε,hε,hε'⟩:=Metric.eventually_nhds_iff.mp hE
  let δ:=min ε (1/2)
  refine ⟨δ,lt_min hε (by norm_num),by dsimp [δ];exact (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro r hr hδ
  have D:dist r (0:ℝ)<ε:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos hr]
    exact hδ.trans_le (min_le_left _ _)
  have E:=hε' D (show r∈({0}:Set ℝ)ᶜ from hr.ne')
  rw [slope_def_field,h0,sub_zero,sub_zero,Real.dist_eq,abs_lt] at E
  have hL:(1/2:ℝ)≤g r/r:=by linarith [E.1]
  have hU:g r/r≤2:=by linarith [E.2]
  exact ⟨(by linarith [(le_div_iff₀ hr).mp hL]),(div_le_iff₀ hr).mp hU⟩

def plateSingularC (d:ℕ):ℝ:=(4*(2:ℝ)^(d+1))⁻¹
lemma plate_singular_C_positive (d:ℕ):0<plateSingularC d:=by unfold plateSingularC;positivity

/-- A genuine lower bound for the singular reduction-of-order mode
comes just from the dyadic interval [r,2r]. This avoids an asymptotic
special-function assertion and includes d=2. -/
theorem plate_actual_singular_primitive_lower {d:ℕ}(hd:2≤d){z:ℝ}
    (hPos:∀t:ℝ,0 < t → t ≤ 1 → 0 < plateActualGroundMode d z t)
    {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)
    (hLin:∀t:ℝ,0<t→t<δ→t/2≤plateActualGroundMode d z t∧plateActualGroundMode d z t≤2*t)
    {r:ℝ}(hr:0<r)(hrδ:2*r<δ)(hr1:2*r≤1/2):
    plateSingularC d/r^d≤ -plateInteriorPrimitive (fun x=>(plateGroundWeight d z x)⁻¹) r:=by
  let a:ℝ→ℝ:=fun x=>(plateGroundWeight d z x)⁻¹
  have ha:ContinuousOn a (Ioo (0:ℝ) 1):=
    ((plate_ground_weight_smooth d z).continuousOn.mono (fun _ hx=>hx.1)).inv₀
      (fun t ht=>(plate_ground_weight_pos ht.1 (hPos t ht.1 ht.2.le)).ne')
  have I(u v:ℝ)(hu:0<u)(huv:u≤v)(hv:v<1):IntervalIntegrable a volume u v:=by
    rw [intervalIntegrable_iff]
    exact ((ha.mono (fun _ ht=>⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩)).integrableOn_compact isCompact_Icc).mono_set
      (by rw [uIoc_of_le huv];exact Ioc_subset_Icc_self)
  have hR:0<2*r:=by positivity
  have hR2:r≤2*r:=by linarith
  have hHalf:(1/2:ℝ)<1:=by norm_num
  have h2r:2*r<1:=hr1.trans_lt hHalf
  have I1:=I r (2*r) hr hR2 h2r
  have I2:=I (2*r) (1/2) hR hr1 hHalf
  have hC:0<plateSingularC d:=plate_singular_C_positive d
  let c:ℝ:= (4*(2*r)^(d+1))⁻¹
  have E(t:ℝ)(ht:t∈Icc r (2*r)):c≤a t:=by
    have ht0:0<t:=hr.trans_le ht.1
    have htδ:t<δ:=ht.2.trans_lt hrδ
    have ht1:t≤1:=htδ.le.trans hδ1
    have hG:=hPos t ht0 ht1
    have hB:plateActualGroundMode d z t≤2*t:=(hLin t ht0 htδ).2
    have hA:0<plateGroundWeight d z t:=plate_ground_weight_pos ht0 hG
    have H:plateGroundWeight d z t≤4*t^(d+1):=by
      unfold plateGroundWeight plateSLWeight
      have P:(plateActualGroundMode d z t)^2≤(2*t)^2:=
        (sq_le_sq₀ hG.le (by positivity)).2 hB
      have K:=mul_le_mul_of_nonneg_left P (pow_nonneg ht0.le (d-1))
      have hN:(d-1)+2=d+1:=by omega
      rw [←hN,pow_add]
      linarith only [K,show t^(d-1)*(2*t)^2=4*(t^(d-1)*t^2) by ring]
    have H':plateGroundWeight d z t≤4*(2*r)^(d+1):=
      H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 _) (by norm_num))
    exact (inv_le_inv₀ (by positivity) hA).2 H'
  have L:=intervalIntegral.integral_mono_on hR2
    (continuous_const.intervalIntegrable (μ:=volume) r (2*r)) I1 E
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*r-r=r by ring] at L
  have P:0≤∫t in (2*r)..(1/2:ℝ),a t:=intervalIntegral.integral_nonneg hr1
    (fun t ht=>(inv_pos.mpr (plate_ground_weight_pos (hR.trans_le ht.1)
      (hPos t (hR.trans_le ht.1) (ht.2.trans hHalf.le)))).le)
  have Sum:=intervalIntegral.integral_add_adjacent_intervals I1 I2
  have C:r*c=plateSingularC d/r^d:=by
    unfold c plateSingularC
    rw [mul_pow,pow_succ r d]
    field_simp [hr.ne']
  change _≤ -(∫t in (1/2:ℝ)..r,a t)
  rw [intervalIntegral.integral_symm r (1/2),neg_neg,←Sum,←C]
  linarith only [L,P]

/-- Nonintegrability of the positive reciprocal all the way to zero,
proved from its exact finite-interval logarithmic integral. -/
theorem plate_inv_not_integrable_near_zero {δ:ℝ}(hδ:0<δ):
    ¬IntegrableOn (fun r:ℝ=>r⁻¹) (Ioc (0:ℝ) δ) volume:=by
  intro hI
  let M:ℝ:=∫r in Ioc (0:ℝ) δ,r⁻¹
  let r:=δ*Real.exp (-(|M|+1))
  have hr:0<r:=by dsimp [r];positivity
  have hrδ:r<δ:=by
    have H:Real.exp (-(|M|+1))<1:=Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg M])
    dsimp [r]
    nlinarith [mul_lt_mul_of_pos_left H hδ]
  have hSub:Ioc r δ⊆Ioc (0:ℝ) δ:=fun _ ht=>⟨hr.trans ht.1,ht.2⟩
  have E:(∫t in Ioc r δ,t⁻¹)≤M:=setIntegral_mono_set hI
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact (inv_pos.mpr ht.1).le)
    (Eventually.of_forall hSub)
  rw [←intervalIntegral.integral_of_le hrδ.le,integral_inv (by
    rw [uIcc_of_le hrδ.le];intro h;linarith [h.1])] at E
  have H:Real.log (δ/r)=|M|+1:=by
    rw [Real.log_div hδ.ne' hr.ne',show r=δ*Real.exp (-(|M|+1)) from rfl,
      Real.log_mul hδ.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [H] at E
  linarith [le_abs_self M]

#print axioms plate_actual_ground_mode_linear_near_zero
#print axioms plate_actual_singular_primitive_lower
#print axioms plate_inv_not_integrable_near_zero
end
end ChasmanFreePlate
