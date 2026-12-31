import BaurGeneralHoleCost

/-! General radial eigenfunction cutoffs give the genuine Rayleigh
quotient perturbation at arbitrary annular a,b. The lower bound is
obtained from a common fixed interior interval, not assumed as the
desired spectral estimate. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

/-- A regular real radial disk solution of the actual divergence-form
eigenvalue equation, with the outer Dirichlet zero. -/
structure ActualRegularRadialEigen (m:ℕ) (u nu:ℝ) where
  v:ℝ→ℝ
  dv:ℝ→ℝ
  ddv:ℝ→ℝ
  deriv_v:∀ x∈Icc 0 u,HasDerivAt v (dv x) x
  deriv_dv:∀ x∈Icc 0 u,HasDerivAt dv (ddv x) x
  ode:∀ x∈Icc 0 u,ActualRadialEigenODE m nu v dv ddv x
  cont_v:ContinuousOn v (Icc 0 u)
  cont_dv:ContinuousOn dv (Icc 0 u)
  outer:v u=0

def actualGeneralCutoffSeam (m:ℕ) (α:ℝ):ℝ:=if m=0 then 1 else 2*α
def actualGeneralCutoffEta (m:ℕ) (α:ℝ):ℝ→ℝ:=
  if m=0 then actualGeneralLogEta α else actualGeneralLinearEta α
def actualGeneralCutoffD (m:ℕ) (α:ℝ):ℝ→ℝ:=
  if m=0 then actualGeneralLogD α else actualGeneralLinearD α
def actualGeneralCutoffError (m:ℕ) (α C:ℝ):ℝ:=
  if m=0 then C^2/Real.log (1/α) else 2^(m+1)*C^2*α^m

def actualGeneralTrialQ (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ:=
  actualEigenTwoBranchQ m E.v E.dv (actualGeneralCutoffEta m α)
    (actualGeneralCutoffD m α) α (actualGeneralCutoffSeam m α) u

def actualGeneralTrialN (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ:=
  actualEigenTwoBranchN m E.v (actualGeneralCutoffEta m α) α (actualGeneralCutoffSeam m α) u

def actualGeneralTrialRayleigh (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ:=
  actualGeneralTrialQ m α u nu E / actualGeneralTrialN m α u nu E

theorem actual_general_cutoff_seam_bounds (m:ℕ) (α:ℝ) (hα:0<α) (hsmall:α≤1/2):
    α≤actualGeneralCutoffSeam m α ∧ actualGeneralCutoffSeam m α≤1:=by
  unfold actualGeneralCutoffSeam
  split_ifs <;> constructor <;> linarith

theorem actual_general_cutoff_data (m:ℕ) (α:ℝ) (hα:0<α) (hsmall:α≤1/2):
    (∀ x∈Icc α (actualGeneralCutoffSeam m α),
      HasDerivAt (actualGeneralCutoffEta m α) (actualGeneralCutoffD m α x) x)∧
    ContinuousOn (actualGeneralCutoffEta m α) (Icc α (actualGeneralCutoffSeam m α))∧
    ContinuousOn (actualGeneralCutoffD m α) (Icc α (actualGeneralCutoffSeam m α))∧
    actualGeneralCutoffEta m α α=0∧actualGeneralCutoffEta m α (actualGeneralCutoffSeam m α)=1:=by
  by_cases hm:m=0
  · simp only [actualGeneralCutoffSeam,actualGeneralCutoffEta,actualGeneralCutoffD,if_pos hm]
    have ha:α<1:=by linarith
    have hL:=actual_general_log_den_pos α hα ha
    refine ⟨fun x hx=>actual_general_log_deriv α x hα ha (hα.trans_le hx.1),?_,?_,
      actual_general_log_endpoints α hα ha⟩
    · exact ((continuous_id.continuousOn.div_const α).log
        (fun x hx=>(div_pos (hα.trans_le hx.1) hα).ne')).div_const _
    · exact continuousOn_const.div (continuousOn_id.mul continuousOn_const)
        (fun x hx=>(mul_pos (hα.trans_le hx.1) hL).ne')
  · simp only [actualGeneralCutoffSeam,actualGeneralCutoffEta,actualGeneralCutoffD,if_neg hm]
    exact ⟨fun x _=>actual_general_linear_deriv α x,
      (continuous_id.sub continuous_const).continuousOn.div_const _,continuousOn_const,
      actual_general_linear_endpoints α hα⟩

theorem actual_general_trial_defect_identity (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    actualGeneralTrialQ m α u nu E-nu*actualGeneralTrialN m α u nu E=
      ∫ x in α..actualGeneralCutoffSeam m α,actualEigenCutoffCost m E.v (actualGeneralCutoffD m α) x:=by
  let s:=actualGeneralCutoffSeam m α
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hc:=actual_general_cutoff_data m α hα hsmall
  have hsub:Icc α u⊆Icc 0 u:=fun x hx=>⟨hα.le.trans hx.1,hx.2⟩
  exact actual_eigen_two_branch_identity m nu E.v E.dv E.ddv _ _ α s u hs.1 (hs.2.trans hu)
    (fun x hx=>E.deriv_v x (hsub hx)) (fun x hx=>E.deriv_dv x (hsub hx))
    (fun x hx=>E.ode x (hsub hx)) (E.cont_v.mono hsub) (E.cont_dv.mono hsub)
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 E.outer

theorem actual_general_trial_defect_bound (m:ℕ) (α u nu C:ℝ) (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (hu:1≤u) (hC:0≤C)
    (hbound:∀ x∈Icc 0 u,‖E.v x‖≤C):
    actualGeneralTrialQ m α u nu E-nu*actualGeneralTrialN m α u nu E≤actualGeneralCutoffError m α C:=by
  rw [actual_general_trial_defect_identity m α u nu E hα hsmall hu]
  by_cases hm:m=0
  · subst m
    simp only [actualGeneralCutoffSeam,actualGeneralCutoffD,actualGeneralCutoffError,if_true]
    have hsub:Icc α 1⊆Icc 0 u:=fun x hx=>⟨hα.le.trans hx.1,hx.2.trans hu⟩
    exact actual_general_log_cost_bound α C hα (by linarith) hC E.v
      (E.cont_v.mono hsub) (fun x hx=>hbound x (hsub hx))
  · simp only [actualGeneralCutoffSeam,actualGeneralCutoffD,actualGeneralCutoffError,if_neg hm]
    have hsub:Icc α (2*α)⊆Icc 0 u:=fun x hx=>⟨hα.le.trans hx.1,hx.2.trans (by linarith)⟩
    exact actual_general_linear_cost_bound m α C hα hC E.v (E.cont_v.mono hsub)
      (fun x hx=>hbound x (hsub hx))

theorem actual_general_trial_mass_bound (m:ℕ) (α u nu r t c W:ℝ)
    (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (hr:1≤r) (hrt:r<t) (htu:t≤u)
    (hc:0<c) (hW:0<W) (hb:∀ x∈Icc r t,c≤E.v x)
    (hw:∀ x∈Icc r t,W≤w m x):
    0<W*c^2*(t-r) ∧ W*c^2*(t-r)≤actualGeneralTrialN m α u nu E:=by
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hc':=actual_general_cutoff_data m α hα hsmall
  have hsub:Icc α u⊆Icc 0 u:=fun x hx=>⟨hα.le.trans hx.1,hx.2⟩
  exact ⟨mul_pos (mul_pos hW (pow_pos hc 2)) (sub_pos.mpr hrt),actual_general_trial_mass_lower m α (actualGeneralCutoffSeam m α) u r t c W
    hα.le hs.1 (hs.2.trans hr) hrt.le htu hc.le hW.le E.v _ (E.cont_v.mono hsub) hc'.2.1 hb hw⟩

theorem actual_general_trial_rayleigh_bound (m:ℕ) (α u nu C r t c W:ℝ)
    (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (hr:1≤r) (hrt:r<t) (htu:t≤u)
    (hc:0<c) (hW:0<W) (hC:0≤C)
    (hb:∀ x∈Icc r t,c≤E.v x) (hw:∀ x∈Icc r t,W≤w m x)
    (hbound:∀ x∈Icc 0 u,‖E.v x‖≤C):
    actualGeneralTrialRayleigh m α u nu E≤nu+actualGeneralCutoffError m α C/(W*c^2*(t-r)):=by
  have hm:=actual_general_trial_mass_bound m α u nu r t c W E hα hsmall hr hrt htu hc hW hb hw
  have hd:=actual_general_trial_defect_bound m α u nu C E hα hsmall (by linarith) hC hbound
  have hE:0≤actualGeneralCutoffError m α C:=by
    unfold actualGeneralCutoffError
    split_ifs
    · exact div_nonneg (sq_nonneg _) (actual_general_log_den_pos α hα (by linarith)).le
    · positivity
  have hN:=hm.1.trans_le hm.2
  unfold actualGeneralTrialRayleigh
  calc
    _≤(nu*actualGeneralTrialN m α u nu E+actualGeneralCutoffError m α C)/actualGeneralTrialN m α u nu E:=
      div_le_div_of_nonneg_right (by linarith) hN.le
    _=nu+actualGeneralCutoffError m α C/actualGeneralTrialN m α u nu E:=by
      rw [add_div,mul_div_cancel_right₀ _ hN.ne']
    _≤_:=add_le_add_left (div_le_div_of_nonneg_left hE hm.1 hm.2) _

#print axioms BaurAnnulus.actual_general_cutoff_seam_bounds
#print axioms BaurAnnulus.actual_general_cutoff_data
#print axioms BaurAnnulus.actual_general_trial_defect_identity
#print axioms BaurAnnulus.actual_general_trial_defect_bound
#print axioms BaurAnnulus.actual_general_trial_mass_bound
#print axioms BaurAnnulus.actual_general_trial_rayleigh_bound
end BaurAnnulus
