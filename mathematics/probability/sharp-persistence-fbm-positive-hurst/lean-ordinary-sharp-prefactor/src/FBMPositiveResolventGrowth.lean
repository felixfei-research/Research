import FBMPositivePowerResolvent

/-!
Growth and positive eigenpair without a complex spectrum, for the
actual killed fBM L² kernel. Use the nonnegative L² cone, its norm
monotonicity, and the positive-operator norm bound from pointwise modulus.
-/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => (E →L[ℝ] E)

structure ConeNormControl (C : ClosedPositiveCone E) where
  mono : ∀ {x y : E}, x ∈ C.carrier → y-x ∈ C.carrier → ‖x‖ ≤ ‖y‖
  operator_bound : ∀ {T : End}, ConePreserving C T → ∀ {M : ℝ}, 0 ≤ M →
    (∀ x ∈ C.carrier, ‖T x‖ ≤ M*‖x‖) → ‖T‖ ≤ M

theorem positiveResolvent_apply_sub {T R : End} {a : ℝ}
    (hEq : (a • (1 : End)-T)*R = 1) (x : E) :
    a • R x - T (R x) = x := by
  simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] using
    congrArg (fun P : End ↦ P x) hEq

theorem positiveResolvent_apply_recursion {T R : End} {a : ℝ} (ha : 0 < a)
    (hEq : (a • (1 : End)-T)*R = 1) (x : E) :
    R x = a⁻¹ • x + a⁻¹ • T (R x) := by
  have h := sub_eq_iff_eq_add.mp (positiveResolvent_apply_sub hEq x)
  have hp := congrArg (fun y : E ↦ (a⁻¹ : ℝ) • y) h
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using hp

theorem positiveResolvent_dominates_powers {C : ClosedPositiveCone E}
    {T R : End} (hT : ConePreserving C T) (hR : ConePreserving C R)
    {a : ℝ} (ha : 0 < a) (hEq : (a • (1 : End)-T)*R = 1) {x : E}
    (hx : x ∈ C.carrier) (n : ℕ) :
    R x - ((a⁻¹)^(n+1) : ℝ) • (T^n) x ∈ C.carrier := by
  have haInv : 0 ≤ (a⁻¹ : ℝ) := inv_nonneg.mpr ha.le
  have hRec := positiveResolvent_apply_recursion ha hEq x
  induction n with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,ContinuousLinearMap.one_apply]
    have hZero : R x-(a⁻¹ : ℝ) • x = a⁻¹ • T (R x) := by
      nth_rw 1 [hRec]
      abel
    rw [hZero]
    exact C.smul_mem haInv (hT _ (hR _ hx))
  | succ n ih =>
    let z := ((a⁻¹)^(n+1) : ℝ) • (T^n) x
    have hz : R x-z ∈ C.carrier := ih
    have hp : a⁻¹ • x + a⁻¹ • T (R x-z) ∈ C.carrier :=
      C.add_mem (C.smul_mem haInv hx) (C.smul_mem haInv (hT _ hz))
    convert hp using 1
    rw [map_sub,smul_sub,← add_sub_assoc,← hRec,show z = ((a⁻¹)^(n+1) : ℝ) • (T^n) x from rfl]
    rw [map_smul,smul_smul,← pow_succ',← ContinuousLinearMap.mul_apply,← pow_succ']

theorem positiveResolvent_parameter_bounds_growth {C : ClosedPositiveCone E}
    (hC : ConeNormControl C) {T R : End} (hT : ConePreserving C T)
    (hR : ConePreserving C R) {a : ℝ} (ha : 0 < a) (hEq : (a • (1 : End)-T)*R = 1) :
    a ∈ positivePowerGrowthSet T := by
  refine ⟨ha,‖R‖*a,mul_nonneg (norm_nonneg _) ha.le,?_⟩
  intro n
  apply hC.operator_bound (hT.pow n) (by positivity)
  intro x hx
  have hInv : 0 ≤ (a⁻¹ : ℝ) := inv_nonneg.mpr ha.le
  have hW := hC.mono (C.smul_mem (pow_nonneg hInv (n+1)) ((hT.pow n) x hx))
    (positiveResolvent_dominates_powers hT hR ha hEq hx n)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hInv (n+1)),inv_pow] at hW
  have hDiv : ‖(T^n) x‖ / a^(n+1) ≤ ‖R‖*‖x‖ := by
    rw [div_eq_inv_mul]
    exact hW.trans (R.le_opNorm x)
  have h := (div_le_iff₀ (pow_pos ha (n+1))).mp hDiv
  calc
    ‖(T^n) x‖ ≤ ‖R‖*‖x‖*a^(n+1) := h
    _ = ‖R‖*a*a^n*‖x‖ := by rw [pow_succ]; ring

theorem positiveResolvent_norm_blowup [CompleteSpace E] {C : ClosedPositiveCone E}
    (hC : ConeNormControl C) {T R : End} (hT : ConePreserving C T)
    (hr : 0 < positivePowerGrowth T) {a : ℝ} (ha : positivePowerGrowth T < a)
    (hR : ConePreserving C R) (hEq : (a • (1 : End)-T)*R = 1) :
    1 ≤ (a-positivePowerGrowth T)*‖R‖ := by
  by_contra! hgap
  let r := positivePowerGrowth T
  have hr₀ : 0 < r := hr
  let ε := (1-(a-r)*‖R‖)/(2*(‖R‖+1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by positivity)
  let d := min (r/2) ε
  have hd : 0 < d := lt_min (half_pos hr₀) hε
  let b := r-d
  have hbr : b < r := sub_lt_self r hd
  have hb : 0 < b := sub_pos.mpr ((min_le_left (r/2) ε).trans_lt (by linarith [hr₀]))
  have hWidth : d*‖R‖ ≤ ε*(‖R‖+1) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  have hGap : (a-b)*‖R‖ < 1 := by
    have hMul : ε*(2*(‖R‖+1)) = 1-(a-r)*‖R‖ :=
      div_mul_cancel₀ _ (by positivity)
    change (a-(r-d))*‖R‖ < 1
    linarith [show (a-(r-d))*‖R‖ = (a-r)*‖R‖ + d*‖R‖ by ring,
      show ε*(2*(‖R‖+1)) = 2*(ε*(‖R‖+1)) by ring]
  obtain ⟨R',hR',hEq'⟩ := continue_positive_resolvent_down hR
    (hbr.le.trans ha.le) hGap hEq
  have hB := positiveResolvent_parameter_bounds_growth hC hT hR' hb hEq'
  exact (not_le_of_gt hbr) (csInf_le (positivePowerGrowthSet_bddBelow T) hB)

set_option maxHeartbeats 650000 in
theorem positiveCompact_growth_eigenvector [CompleteSpace E] {C : ClosedPositiveCone E}
    (hC : ConeNormControl C) {T : End} (hT : ConePreserving C T) (hComp : IsCompactOperator T)
    (hr : 0 < positivePowerGrowth T) :
    ∃ u : E, u ∈ C.carrier ∧ ‖u‖ = 1 ∧ T u = positivePowerGrowth T • u := by
  let r := positivePowerGrowth T
  let a (n : ℕ) := r+1/((n : ℝ)+1)
  have ha (n : ℕ) : r < a n := lt_add_of_pos_right _ (by positivity)
  have ha0 (n : ℕ) : 0 < a n := hr.trans (ha n)
  have hAlim : Tendsto a atTop (𝓝 r) := by
    simpa only [a,add_zero] using (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
  choose R hR hRe using fun n ↦ positive_resolvent_above_growth hT (ha n)
  have hNorm (n : ℕ) : (n : ℝ)+1 ≤ ‖R n‖ := by
    have h := positiveResolvent_norm_blowup hC hT hr (ha n) (hR n) (hRe n)
    have he : a n-r = 1/((n : ℝ)+1) := by dsimp [a]; ring
    change 1 ≤ (a n-r)*‖R n‖ at h
    rw [he,div_mul_eq_mul_div,one_mul] at h
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp h
  have hLarge (n : ℕ) :
      ∃ x ∈ C.carrier, (((n : ℝ)+1)/2)*‖x‖ < ‖R n x‖ := by
    by_contra! h
    have hn := hC.operator_bound (hR n) (by positivity : 0 ≤ (((n : ℝ)+1)/2)) h
    linarith [hNorm n,show (0 : ℝ) ≤ n by positivity]
  choose x hx hxLarge using hLarge
  have hRx (n : ℕ) : 0 < ‖R n (x n)‖ :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt (hxLarge n)
  let u (n : ℕ) := (‖R n (x n)‖)⁻¹ • R n (x n)
  have hu (n : ℕ) : u n ∈ C.carrier :=
    C.smul_mem (inv_nonneg.mpr (hRx n).le) (hR n _ (hx n))
  have hNu (n : ℕ) : ‖u n‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hRx n).le),inv_mul_cancel₀ (hRx n).ne']
  let v (n : ℕ) := a n • u n - T (u n)
  have hVeq (n : ℕ) : v n = (‖R n (x n)‖)⁻¹ • x n := by
    have h := congrArg (fun y : E ↦ (‖R n (x n)‖)⁻¹ • y)
      (positiveResolvent_apply_sub (hRe n) (x n))
    simpa only [v,u,smul_sub,smul_comm ((‖R n (x n)‖)⁻¹ : ℝ) (a n),map_smul] using h
  have hVnorm (n : ℕ) : ‖v n‖ ≤ 2/((n : ℝ)+1) := by
    rw [hVeq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hRx n).le),
      ← div_eq_inv_mul]
    apply (div_le_iff₀ (hRx n)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    have hRatio : (((n : ℝ)+1)*‖x n‖)/2 < ‖R n (x n)‖ := by
      simpa only [div_mul_eq_mul_div] using hxLarge n
    have hLarge' := (div_lt_iff₀ (by norm_num : 0 < (2 : ℝ))).mp hRatio
    simpa only [mul_comm] using hLarge'.le
  have hVlim : Tendsto v atTop (𝓝 0) := by
    refine squeeze_zero_norm hVnorm ?_
    have hDen : Tendsto (fun n : ℕ ↦ ((n : ℝ)+1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hTwo : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    have hProduct : Tendsto (fun n : ℕ ↦ (2 : ℝ)*((n : ℝ)+1)⁻¹) atTop (𝓝 ((2 : ℝ)*0)) :=
      hTwo.mul hDen
    simpa only [div_eq_mul_inv,mul_zero] using hProduct
  have hCL : IsCompactOperator T.toLinearMap := hComp
  have hF : IsCompact (closure (T '' closedBall 0 1)) :=
    hCL.isCompact_closure_image_closedBall 1
  have hTu (n : ℕ) : T (u n) ∈ closure (T '' closedBall 0 1) :=
    subset_closure ⟨u n,by rw [mem_closedBall,dist_zero_right,hNu n],rfl⟩
  obtain ⟨w,_,q,hq,hW⟩ := hF.tendsto_subseq hTu
  have haQ := hAlim.comp hq.tendsto_atTop
  have hvQ := hVlim.comp hq.tendsto_atTop
  let ψ : E := r⁻¹ • w
  have he (n : ℕ) : u (q n) = (a (q n))⁻¹ • (v (q n)+T (u (q n))) := by
    rw [show v (q n)+T (u (q n)) = a (q n) • u (q n) by exact sub_add_cancel _ _,
      smul_smul,inv_mul_cancel₀ (ha0 _).ne',one_smul]
  have hψ : Tendsto (u ∘ q) atTop (𝓝 ψ) := by
    have hDone := (haQ.inv₀ hr.ne').smul (hvQ.add hW)
    rw [zero_add] at hDone
    exact (tendsto_congr' (Eventually.of_forall he)).mpr hDone
  have hψC : ψ ∈ C.carrier := C.isClosed_carrier.mem_of_tendsto hψ (Eventually.of_forall fun n ↦ hu _)
  have hNormLim : Tendsto (fun n : ℕ ↦ ‖u (q n)‖) atTop (𝓝 ‖ψ‖) :=
    continuous_norm.continuousAt.tendsto.comp hψ
  have hNormConst : Tendsto (fun n : ℕ ↦ ‖u (q n)‖) atTop (𝓝 (1 : ℝ)) := by
    rw [show (fun n : ℕ ↦ ‖u (q n)‖) = (fun _ : ℕ ↦ (1 : ℝ)) from funext fun n ↦ hNu (q n)]
    exact tendsto_const_nhds
  have hψN : ‖ψ‖ = 1 := tendsto_nhds_unique hNormLim hNormConst
  have hψT : T ψ = w := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hψ) hW
  have hψscale : r • ψ = w := by dsimp [ψ]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  exact ⟨ψ,hψC,hψN,hψT.trans hψscale.symm⟩

#print axioms positiveResolvent_parameter_bounds_growth
#print axioms positiveResolvent_norm_blowup
#print axioms positiveCompact_growth_eigenvector

end PositiveHurstFBM
