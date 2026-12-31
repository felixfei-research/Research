import BaurGeneralEigenCutoffIdentity

/-! Explicit general small-hole cutoffs (arbitrary positive a), their
classical derivative and endpoint laws, genuine weighted cost bounds
and a fixed interior interval lower bound for the trial mass. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualGeneralLinearEta (α x:ℝ):ℝ:=(x-α)/α
def actualGeneralLinearD (α:ℝ) (_:ℝ):ℝ:=1/α
def actualGeneralLogEta (α x:ℝ):ℝ:=Real.log (x/α)/Real.log (1/α)
def actualGeneralLogD (α x:ℝ):ℝ:=1/(x*Real.log (1/α))

theorem actual_general_linear_deriv (α x:ℝ):HasDerivAt (actualGeneralLinearEta α) (actualGeneralLinearD α x) x:=by
  unfold actualGeneralLinearEta actualGeneralLinearD
  exact ((hasDerivAt_id x).sub_const α).div_const α

theorem actual_general_linear_endpoints (α:ℝ) (hα:0<α):
    actualGeneralLinearEta α α=0∧actualGeneralLinearEta α (2*α)=1:=by
  constructor
  · simp [actualGeneralLinearEta]
  · unfold actualGeneralLinearEta
    field_simp [hα.ne']
    ring

theorem actual_general_log_den_pos (α:ℝ) (hα:0<α) (hα1:α<1):
    0<Real.log (1/α):=Real.log_pos ((one_lt_div hα).mpr (by simpa using hα1))

theorem actual_general_log_deriv (α x:ℝ) (hα:0<α) (hα1:α<1) (hx:0<x):
    HasDerivAt (actualGeneralLogEta α) (actualGeneralLogD α x) x:=by
  have h0:=((hasDerivAt_id x).div_const α).log (div_pos hx hα).ne'
  unfold actualGeneralLogEta actualGeneralLogD
  convert h0.div_const (Real.log (1/α)) using 1
  simp
  field_simp [hα.ne',hx.ne',(actual_general_log_den_pos α hα hα1).ne']

theorem actual_general_log_endpoints (α:ℝ) (hα:0<α) (hα1:α<1):
    actualGeneralLogEta α α=0∧actualGeneralLogEta α 1=1:=by
  constructor
  · simp [actualGeneralLogEta,hα.ne']
  · exact div_self (actual_general_log_den_pos α hα hα1).ne'

theorem actual_general_p_le (m:ℕ) (x:ℝ) (hx:0≤x):p m x≤x^(m+1):=by
  unfold p
  have h:Real.exp (-x)≤1:=by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hx _)).trans_eq (mul_one _)

theorem actual_general_linear_cost_bound (m:ℕ) (α C:ℝ) (hα:0<α) (hC:0≤C)
    (v:ℝ→ℝ) (hv:ContinuousOn v (Icc α (2*α))) (hbound:∀ x∈Icc α (2*α),‖v x‖≤C):
    (∫ x in α..2*α,actualEigenCutoffCost m v (actualGeneralLinearD α) x)≤
      2^(m+1)*C^2*α^m:=by
  have hl:α≤2*α:=by linarith
  rw [intervalIntegral.integral_of_le hl,←integral_Icc_eq_integral_Ioc]
  let K:ℝ:=(2*α)^(m+1)*C^2*(1/α)^2
  have hI:IntegrableOn (actualEigenCutoffCost m v (actualGeneralLinearD α)) (Icc α (2*α)):=
    ContinuousOn.integrableOn_Icc (((p_continuous m).continuousOn.mul (hv.pow 2)).mul (continuousOn_const.pow 2))
  have hK:IntegrableOn (fun _ : ℝ=>K) (Icc α (2*α)):=
    continuousOn_const.integrableOn_Icc
  have hb:∀ x∈Icc α (2*α),actualEigenCutoffCost m v (actualGeneralLinearD α) x≤K:=by
    intro x hx
    have hx0:0≤x:=hα.le.trans hx.1
    have hv':(v x)^2≤C^2:=by
      have hh:=pow_le_pow_left₀ (norm_nonneg (v x)) (hbound x hx) 2
      simpa only [Real.norm_eq_abs,sq_abs] using hh
    unfold actualEigenCutoffCost actualGeneralLinearD K
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul ((actual_general_p_le m x hx0).trans (pow_le_pow_left₀ hx0 hx.2 _)) hv'
      (sq_nonneg _) (by positivity)
  calc
    _≤∫ x in Icc α (2*α),K:=setIntegral_mono_on hI hK measurableSet_Icc hb
    _=α*K:=by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc]; rw [max_eq_left (by linarith:0≤2*α-α)]; ring
    _=_:=by
      unfold K
      rw [mul_pow,pow_succ α]
      field_simp [hα.ne']

theorem actual_general_log_cost_bound (α C:ℝ) (hα:0<α) (hα1:α<1) (hC:0≤C)
    (v:ℝ→ℝ) (hv:ContinuousOn v (Icc α 1)) (hbound:∀ x∈Icc α 1,‖v x‖≤C):
    (∫ x in α..1,actualEigenCutoffCost 0 v (actualGeneralLogD α) x)≤
      C^2/Real.log (1/α):=by
  let L:=Real.log (1/α)
  have hL:0<L:=actual_general_log_den_pos α hα hα1
  rw [intervalIntegral.integral_of_le hα1.le,←integral_Icc_eq_integral_Ioc]
  have hd:ContinuousOn (actualGeneralLogD α) (Icc α 1):=
    continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      (fun x hx=>(mul_pos (hα.trans_le hx.1) hL).ne')
  have hi:IntegrableOn (actualEigenCutoffCost 0 v (actualGeneralLogD α)) (Icc α 1):=
    ContinuousOn.integrableOn_Icc (((p_continuous 0).continuousOn.mul (hv.pow 2)).mul (hd.pow 2))
  have hdom:IntegrableOn (fun x:ℝ=>(C^2/L^2)*x⁻¹) (Icc α 1):=(inv_integrable hα).const_mul _
  have hb:∀ x∈Icc α 1,actualEigenCutoffCost 0 v (actualGeneralLogD α) x≤(C^2/L^2)*x⁻¹:=by
    intro x hx
    have hx0:0<x:=hα.trans_le hx.1
    have hp:=actual_general_p_le 0 x hx0.le
    simp only [Nat.zero_add,pow_one] at hp
    have hv':(v x)^2≤C^2:=by
      have hh:=pow_le_pow_left₀ (norm_nonneg (v x)) (hbound x hx) 2
      simpa only [Real.norm_eq_abs,sq_abs] using hh
    calc
      _≤x*C^2*(1/(x*L))^2:=by
        unfold actualEigenCutoffCost actualGeneralLogD L
        exact mul_le_mul_of_nonneg_right (mul_le_mul hp hv' (sq_nonneg _) hx0.le) (sq_nonneg _)
      _=_:=by field_simp [hx0.ne',hL.ne']
  calc
    _≤∫ x in Icc α 1,(C^2/L^2)*x⁻¹:=setIntegral_mono_on hi hdom measurableSet_Icc hb
    _=(C^2/L^2)*L:=by rw [MeasureTheory.integral_const_mul,physical_inv_integral hα hα1.le]
    _=_:=by unfold L; field_simp [hL.ne']

theorem actual_general_trial_mass_lower (m:ℕ) (l s u r t c W:ℝ)
    (hl:0≤l) (hls:l≤s) (hsr:s≤r) (hrt:r≤t) (htu:t≤u)
    (hc:0≤c) (hW:0≤W)
    (v eta:ℝ→ℝ) (hv:ContinuousOn v (Icc l u)) (heta:ContinuousOn eta (Icc l s))
    (hb:∀ x∈Icc r t,c≤v x) (hw:∀ x∈Icc r t,W≤w m x):
    W*c^2*(t-r)≤actualEigenTwoBranchN m v eta l s u:=by
  have hsu:s≤u:=hsr.trans (hrt.trans htu)
  have hL:Icc l s⊆Icc l u:=fun x hx=>⟨hx.1,hx.2.trans hsu⟩
  have hR:Icc s u⊆Icc l u:=fun x hx=>⟨hls.trans hx.1,hx.2⟩
  have hiL:IntervalIntegrable (actualEigenCutoffN m v eta) volume l s:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hls]
    exact (w_continuous m).continuousOn.mul (((hv.mono hL).mul heta).pow 2)
  have hLnonneg:0≤∫ x in l..s,actualEigenCutoffN m v eta x:=by
    apply intervalIntegral.integral_nonneg hls
    intro x hx
    have hx0:0≤x:=hl.trans hx.1
    unfold actualEigenCutoffN w
    positivity
  have hiR:IntegrableOn (actualEigenCutoffN m v (fun _=>1)) (Icc s u):=
    ContinuousOn.integrableOn_Icc ((w_continuous m).continuousOn.mul (((hv.mono hR).mul continuousOn_const).pow 2))
  have hsub:Icc r t⊆Icc s u:=fun x hx=>⟨hsr.trans hx.1,hx.2.trans htu⟩
  have hsmall:IntegrableOn (actualEigenCutoffN m v (fun _=>1)) (Icc r t):=hiR.mono_set hsub
  have hnn:0≤ᵐ[volume.restrict (Icc s u)] actualEigenCutoffN m v (fun _=>1):=by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc s u))] with x hx
    have hx0:0≤x:=hl.trans (hls.trans hx.1)
    unfold actualEigenCutoffN w
    positivity
  have hmono: (∫ x in Icc r t,actualEigenCutoffN m v (fun _=>1) x)≤
      ∫ x in Icc s u,actualEigenCutoffN m v (fun _=>1) x:=
    setIntegral_mono_set hiR hnn (Eventually.of_forall hsub)
  have hbase: (∫ x in Icc r t,W*c^2)≤∫ x in Icc r t,actualEigenCutoffN m v (fun _=>1) x:=by
    apply setIntegral_mono_on continuousOn_const.integrableOn_Icc hsmall measurableSet_Icc
    intro x hx
    unfold actualEigenCutoffN
    simp only [mul_one]
    exact mul_le_mul (hw x hx) (pow_le_pow_left₀ hc (hb x hx) 2) (sq_nonneg _) (hW.trans (hw x hx))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hrt)] at hbase
  unfold actualEigenTwoBranchN
  rw [intervalIntegral.integral_of_le hsu,←integral_Icc_eq_integral_Ioc]
  linarith [hbase.trans hmono]

#print axioms BaurAnnulus.actual_general_linear_deriv
#print axioms BaurAnnulus.actual_general_linear_endpoints
#print axioms BaurAnnulus.actual_general_log_den_pos
#print axioms BaurAnnulus.actual_general_log_deriv
#print axioms BaurAnnulus.actual_general_log_endpoints
#print axioms BaurAnnulus.actual_general_p_le
#print axioms BaurAnnulus.actual_general_linear_cost_bound
#print axioms BaurAnnulus.actual_general_log_cost_bound
#print axioms BaurAnnulus.actual_general_trial_mass_lower
end BaurAnnulus
