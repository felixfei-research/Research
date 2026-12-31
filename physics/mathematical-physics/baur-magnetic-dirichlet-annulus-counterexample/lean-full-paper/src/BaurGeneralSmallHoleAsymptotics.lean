import BaurGeneralSectorOrdering

/-! All-n small-hole radial mechanism at fixed outer radius beta:
strict sector-order at beta, actual negative outer derivative of
the highest relevant sector, and explicit vanishing errors (linear
cutoff quadratic or smaller in that sector). The result is a
uniform strict bound on every one of the first n actual radial
trial quotients, without postulating the asymptotic inequalities. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped Topology
namespace BaurAnnulus

theorem actual_general_cutoff_error_tendsto (m:ℕ) (C:ℝ):
    Tendsto (fun α=>actualGeneralCutoffError m α C) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  by_cases hm:m=0
  · have hlog:Tendsto (fun α:ℝ=>Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop:=by
      simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp
        (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    have h:=tendsto_const_nhds (x:=C^2) |>.mul hlog.inv_tendsto_atTop
    simpa [actualGeneralCutoffError,hm,div_eq_mul_inv] using h
  · have hi:Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
    have h:=tendsto_const_nhds (x:=(2:ℝ)^(m+1)*C^2) |>.mul (hi.pow m)
    simpa only [actualGeneralCutoffError,if_neg hm,zero_pow hm,mul_zero] using h

theorem actual_general_cutoff_error_div_tendsto (m:ℕ) (C M:ℝ):
    Tendsto (fun α=>actualGeneralCutoffError m α C/M) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have h:=(actual_general_cutoff_error_tendsto m C).div_const M
  simpa using h

/-- For labels m≥2 the explicit bound is o(a), proved here by its
actual polynomial power and the one-sided limit, not assumed. -/
theorem actual_general_cutoff_error_smaller_than_linear (m:ℕ) (hm:2≤m)
    (C M D:ℝ) (hM:0<M) (hD:0<D):
    ∀ᶠ α in 𝓝[>] (0:ℝ),actualGeneralCutoffError m α C/M < D*α:=by
  let K:ℝ:=2^(m+1)*C^2/M
  have hK:0≤K:=by unfold K; positivity
  have hi:Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have hLim:Tendsto (fun α:ℝ=>K*α) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using tendsto_const_nhds (x:=K) |>.mul hi
  have hsmall:∀ᶠ α in 𝓝[>] (0:ℝ),K*α<D:=hLim.eventually (Iio_mem_nhds hD)
  have hα1:∀ᶠ α in 𝓝[>] (0:ℝ),α<1:=hi.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hsmall,hα1,self_mem_nhdsWithin] with α hsmall' hα1' (hα:0<α)
  have hm0:m≠0:=by omega
  have hmEq:m=2+(m-2):=by omega
  have hp:α^m≤α^2:=by
    rw [hmEq,pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hα.le hα1'.le) (sq_nonneg _)).trans_eq (mul_one _)
  calc
    _=K*α^m:=by unfold actualGeneralCutoffError K; rw [if_neg hm0]; ring
    _≤K*α^2:=mul_le_mul_of_nonneg_left hp hK
    _=(K*α)*α:=by ring
    _<D*α:=mul_lt_mul_of_pos_right hsmall' hα

/-- Regular radial eigenfunction family and its ordinary compact
parameter bounds at the chosen beta. This is an ODE realization
premise (positive regular branches and continuity), not a
premise of spectral ordering, a hole-cost estimate, or a
negative outer-radius slope. -/
structure ActualGeneralRadialBranchFamily (n:ℕ) (beta:ℝ) where
  nu:ℕ→ℝ→ℝ
  base:∀ m,ActualPositiveRadialEigen m beta (nu m beta)
  eig:(m:ℕ)→(α:ℝ)→ActualRegularRadialEigen m (beta+α) (nu m (beta+α))
  continuous:∀ m,ContinuousAt (nu m) beta
  param:ActualRegularRadialParameter (n-1) beta (nu (n-1) beta) (base (n-1)).toActualRegularRadialEigen
  slope:ℝ
  derivative:HasDerivAt (nu (n-1)) slope beta
  boundary_diff:slope*param.V beta+(base (n-1)).dv beta=0
  norm_pos:0<actualRadialEigenNorm (n-1) beta (nu (n-1) beta) (base (n-1)).toActualRegularRadialEigen
  r:ℝ
  t:ℝ
  c:ℝ
  W:ℝ
  C:ℝ
  r_ge:1≤r
  rt:r<t
  t_le:t≤beta
  c_pos:0<c
  W_pos:0<W
  C_nonneg:0≤C
  weight_lower:∀ m<n,∀ x∈Icc r t,W≤w m x
  regular_bounds:∀ᶠ α in 𝓝[>] (0:ℝ),∀ m<n,
    (∀ x∈Icc r t,c≤(eig m α).v x) ∧ (∀ x∈Icc 0 (beta+α),‖(eig m α).v x‖≤C)

theorem actual_general_branch_trials_below_original (n:ℕ) (hn:3≤n) (beta:ℝ) (hβ:(n:ℝ)≤beta)
    (A:ActualGeneralRadialBranchFamily n beta):
    ∀ᶠ α in 𝓝[>] (0:ℝ),∀ m<n,
      actualGeneralTrialRayleigh m α (beta+α) (A.nu m (beta+α)) (A.eig m α)<A.nu (n-1) beta:=by
  let M:=A.W*A.c^2*(A.t-A.r)
  have hM:0<M:=mul_pos (mul_pos A.W_pos (pow_pos A.c_pos 2)) (sub_pos.mpr A.rt)
  have hβ0:0<beta:=by
    have hn':(3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    linarith
  have horder:StrictMono (fun m=>A.nu m beta):=actual_positive_sectors_strict_mono beta hβ0 _ A.base
  obtain ⟨D,hD,hGain⟩:=actual_radial_outer_gain (n-1) beta A.slope (A.nu (n-1))
    (A.base (n-1)).toActualRegularRadialEigen A.param hβ0 A.norm_pos A.boundary_diff A.derivative
  have hn2:2≤n-1:=by omega
  have hTarget:=actual_general_cutoff_error_smaller_than_linear (n-1) hn2 A.C M D hM hD
  have hLow(m:Fin n):m.val<n-1→∀ᶠ α in 𝓝[>] (0:ℝ),
      A.nu m.val (beta+α)+actualGeneralCutoffError m.val α A.C/M<A.nu (n-1) beta:=by
    intro hm
    have hlim:Tendsto (fun α:ℝ=>beta+α) (𝓝[>] (0:ℝ)) (𝓝 beta):=by
      have hi:Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
      simpa using tendsto_const_nhds (x:=beta) |>.add hi
    have hNu:Tendsto (fun α:ℝ=>A.nu m.val (beta+α)) (𝓝[>] (0:ℝ)) (𝓝 (A.nu m.val beta)):=
      (A.continuous m.val).tendsto.comp hlim
    have hE:=actual_general_cutoff_error_div_tendsto m.val A.C M
    have hSum:Tendsto (fun α:ℝ=>A.nu m.val (beta+α)+actualGeneralCutoffError m.val α A.C/M)
        (𝓝[>] (0:ℝ)) (𝓝 (A.nu m.val beta)):=by simpa using hNu.add hE
    exact hSum.eventually (Iio_mem_nhds (horder hm))
  have hAll:∀ᶠ α in 𝓝[>] (0:ℝ),∀ m:Fin n,m.val<n-1→
      A.nu m.val (beta+α)+actualGeneralCutoffError m.val α A.C/M<A.nu (n-1) beta:=by
    simp only [eventually_all]
    exact hLow
  have hαhalf:∀ᶠ α in 𝓝[>] (0:ℝ),α<1/2:=
    (show Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hαhalf,hTarget,hGain,hAll,A.regular_bounds]
    with α (hα:0<α) hsmall hT hG hAll' hB
  intro m hm
  have hR:=actual_general_trial_rayleigh_bound m α (beta+α) (A.nu m (beta+α))
    A.C A.r A.t A.c A.W (A.eig m α) hα hsmall.le A.r_ge A.rt
    (A.t_le.trans (by linarith)) A.c_pos A.W_pos A.C_nonneg (hB m hm).1 (A.weight_lower m hm) (hB m hm).2
  change actualGeneralTrialRayleigh m α (beta+α) (A.nu m (beta+α)) (A.eig m α)≤
    A.nu m (beta+α)+actualGeneralCutoffError m α A.C/M at hR
  by_cases hmid:m<n-1
  · exact hR.trans_lt (hAll' ⟨m,hm⟩ hmid)
  · have hEq:m=n-1:=by omega
    subst m
    exact hR.trans_lt (by linarith)

#print axioms BaurAnnulus.actual_general_cutoff_error_tendsto
#print axioms BaurAnnulus.actual_general_cutoff_error_div_tendsto
#print axioms BaurAnnulus.actual_general_cutoff_error_smaller_than_linear
#print axioms BaurAnnulus.actual_general_branch_trials_below_original
end BaurAnnulus
