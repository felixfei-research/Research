import BaurGeneralSmallHoleAsymptotics

/-! Genuine radial physical trial for arbitrary mode, inner hole
and enlarged radius. The scalar seam agrees in value, the one-sided
classical derivatives are used off it, and the physical r-integrals
are the exact weighted eigenfunction-cutoff Q/N values. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped NNReal Topology
namespace BaurAnnulus

def actualGeneralCutProfile (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu) (x:ℝ):ℝ:=
  if x<actualGeneralCutoffSeam m α then E.v x*actualGeneralCutoffEta m α x else E.v x

def actualGeneralCutProfileD (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu) (x:ℝ):ℝ:=
  if x<actualGeneralCutoffSeam m α then E.dv x*actualGeneralCutoffEta m α x+
    E.v x*actualGeneralCutoffD m α x else E.dv x

def actualGeneralPhysicalU (B:ℝ) (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ→ℝ:=
  actualRadialTrial B m (actualGeneralCutProfile m α u nu E)

def actualGeneralPhysicalD (B:ℝ) (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ→ℝ:=
  actualRadialTrialDerivative B m (actualGeneralCutProfile m α u nu E) (actualGeneralCutProfileD m α u nu E)

theorem actual_general_seam_gt (m:ℕ) (α:ℝ) (hα:0<α) (hsmall:α≤1/2):
    α<actualGeneralCutoffSeam m α:=by unfold actualGeneralCutoffSeam;split_ifs <;> linarith

theorem actual_general_profile_left (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (x:ℝ) (hx:x∈Icc α (actualGeneralCutoffSeam m α)):
    actualGeneralCutProfile m α u nu E x=E.v x*actualGeneralCutoffEta m α x:=by
  by_cases ht:x<actualGeneralCutoffSeam m α
  · simp [actualGeneralCutProfile,ht]
  · have hEq:x=actualGeneralCutoffSeam m α:=le_antisymm hx.2 (le_of_not_gt ht)
    rw [hEq]
    simp [actualGeneralCutProfile,(actual_general_cutoff_data m α hα hsmall).2.2.2.2]

theorem actual_general_profile_right (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (x:ℝ) (hx:actualGeneralCutoffSeam m α≤x):
    actualGeneralCutProfile m α u nu E x=E.v x:=by simp [actualGeneralCutProfile,not_lt_of_ge hx]

theorem actual_general_profile_derivative (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (x:ℝ) (hx:x∈Ioo α u) (hs:x≠actualGeneralCutoffSeam m α):
    HasDerivAt (actualGeneralCutProfile m α u nu E) (actualGeneralCutProfileD m α u nu E x) x:=by
  have hv:=E.deriv_v x ⟨hα.le.trans hx.1.le,hx.2.le⟩
  by_cases ht:x<actualGeneralCutoffSeam m α
  · have he:HasDerivAt (actualGeneralCutoffEta m α) (actualGeneralCutoffD m α x) x:=
      (actual_general_cutoff_data m α hα hsmall).1 x ⟨hx.1.le,ht.le⟩
    simp only [actualGeneralCutProfileD,if_pos ht]
    apply (hv.mul he).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact if_pos hy
  · have ht':actualGeneralCutoffSeam m α<x:=lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hs)
    simp only [actualGeneralCutProfileD,if_neg ht]
    apply hv.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with y hy
    exact if_neg (not_lt_of_ge hy.le)

theorem actual_general_physical_radial_derivative (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u)
    (r:ℝ) (hr:r∈Ioo (actualRadius B α) (actualRadius B u))
    (hs:r≠actualRadius B (actualGeneralCutoffSeam m α)):
    HasDerivAt (actualGeneralPhysicalU B m α u nu E) (actualGeneralPhysicalD B m α u nu E r) r:=by
  have hrp:0<r:=(actual_radius_positive B α hB hα).trans hr.1
  have hau:α≤u:=by linarith
  have hx:=actual_X_open_interval B α u hB hα hau r hr
  have hn:actualX B r≠actualGeneralCutoffSeam m α:=by
    intro he
    have hsp:0<actualGeneralCutoffSeam m α:=hα.trans (actual_general_seam_gt m α hα hsmall)
    have h:=actual_X_radius B (actualGeneralCutoffSeam m α) hB hsp.le
    have hinj:InjOn (actualX B) (Ici 0):=(actual_X_strictMonoOn B hB).injOn
    exact hs (hinj hrp.le (actual_radius_positive B _ hB hsp).le (he.trans h.symm))
  exact actual_radial_trial_derivative B m _ _ r hrp
    (actual_general_profile_derivative m α u nu E hα hsmall _ hx hn)

theorem actual_general_physical_radial_endpoints (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    actualGeneralPhysicalU B m α u nu E (actualRadius B α)=0 ∧
    actualGeneralPhysicalU B m α u nu E (actualRadius B u)=0:=by
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hc:=actual_general_cutoff_data m α hα hsmall
  unfold actualGeneralPhysicalU actualRadialTrial
  rw [actual_X_radius B α hB hα.le,actual_X_radius B u hB (by linarith)]
  rw [actual_general_profile_left m α u nu E hα hsmall α ⟨le_rfl,hs.1⟩,
    hc.2.2.2.1,mul_zero,mul_zero,actual_general_profile_right m α u nu E u (hs.2.trans hu),E.outer,mul_zero]
  exact ⟨rfl,rfl⟩

/-- The left/right branch profiles and their derivatives. -/
def actualGeneralLeftV (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu) (x:ℝ):ℝ:=
  E.v x*actualGeneralCutoffEta m α x
def actualGeneralLeftD (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu) (x:ℝ):ℝ:=
  E.dv x*actualGeneralCutoffEta m α x+E.v x*actualGeneralCutoffD m α x

theorem actual_general_left_data (m:ℕ) (α u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    (∀ x∈Icc α (actualGeneralCutoffSeam m α),HasDerivAt (actualGeneralLeftV m α u nu E) (actualGeneralLeftD m α u nu E x) x) ∧
    ContinuousOn (actualGeneralLeftV m α u nu E) (Icc α (actualGeneralCutoffSeam m α))∧
    ContinuousOn (actualGeneralLeftD m α u nu E) (Icc α (actualGeneralCutoffSeam m α)):=by
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hc:=actual_general_cutoff_data m α hα hsmall
  have hsub:Icc α (actualGeneralCutoffSeam m α)⊆Icc 0 u:=
    fun x hx=>⟨hα.le.trans hx.1,hx.2.trans (hs.2.trans hu)⟩
  exact ⟨fun x hx=>(E.deriv_v x (hsub hx)).mul (hc.1 x hx),
    (E.cont_v.mono hsub).mul hc.2.1,
    ((E.cont_dv.mono hsub).mul hc.2.1).add ((E.cont_v.mono hsub).mul hc.2.2.1)⟩

theorem actual_general_radial_branch_values_left (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (r:ℝ)
    (hr:r∈Ioo (actualRadius B α) (actualRadius B (actualGeneralCutoffSeam m α))):
    actualGeneralPhysicalU B m α u nu E r=actualRadialTrial B m (actualGeneralLeftV m α u nu E) r ∧
    actualGeneralPhysicalD B m α u nu E r=actualRadialTrialDerivative B m (actualGeneralLeftV m α u nu E) (actualGeneralLeftD m α u nu E) r:=by
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hx:=actual_X_open_interval B α (actualGeneralCutoffSeam m α) hB hα hs.1 r hr
  simp [actualGeneralPhysicalU,actualGeneralPhysicalD,actualRadialTrial,actualRadialTrialDerivative,
    actualGeneralCutProfile,actualGeneralCutProfileD,actualGeneralLeftV,actualGeneralLeftD,hx.2]

theorem actual_general_radial_branch_values_right (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u) (r:ℝ)
    (hr:r∈Ioo (actualRadius B (actualGeneralCutoffSeam m α)) (actualRadius B u)):
    actualGeneralPhysicalU B m α u nu E r=actualRadialTrial B m E.v r ∧
    actualGeneralPhysicalD B m α u nu E r=actualRadialTrialDerivative B m E.v E.dv r:=by
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hx:=actual_X_open_interval B (actualGeneralCutoffSeam m α) u hB (hα.trans_le hs.1) (hs.2.trans hu) r hr
  simp [actualGeneralPhysicalU,actualGeneralPhysicalD,actualRadialTrial,actualRadialTrialDerivative,
    actualGeneralCutProfile,actualGeneralCutProfileD,not_lt_of_ge hx.1.le]

/-- Genuine radial integral identities, including the physical
Jacobian and cancellation of the positive-radius seam terms. -/
theorem actual_general_physical_radial_integrals (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    (∫ r in actualRadius B α..actualRadius B u,(actualGeneralPhysicalU B m α u nu E r)^2*r)=
      ((2/B)^m/B)*actualGeneralTrialN m α u nu E ∧
    (∫ r in actualRadius B α..actualRadius B u,
      ((actualGeneralPhysicalD B m α u nu E r)^2+(actualSlope B m r)^2*(actualGeneralPhysicalU B m α u nu E r)^2)*r)=
      ((2/B)^m/B)*(B*actualGeneralTrialN m α u nu E+2*B*actualGeneralTrialQ m α u nu E):=by
  let s:=actualGeneralCutoffSeam m α
  let ra:=actualRadius B α
  let rs:=actualRadius B s
  let rb:=actualRadius B u
  let L:=actualGeneralLeftV m α u nu E
  let DL:=actualGeneralLeftD m α u nu E
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hsp:0<s:=hα.trans_le hs.1
  have hsu:s≤u:=hs.2.trans hu
  have hlR:ra≤rs:=actual_radius_monotone B hB hs.1
  have hrR:rs≤rb:=actual_radius_monotone B hB hsu
  have hsub:Icc s u⊆Icc 0 u:=fun x hx=>⟨hsp.le.trans hx.1,hx.2⟩
  have hd:=actual_general_left_data m α u nu E hα hsmall hu
  have hli:=actual_branch_radial_integrable B m hB L DL α s hα hs.1 hd.2.1 hd.2.2
  have hri:=actual_branch_radial_integrable B m hB E.v E.dv s u hsp hsu (E.cont_v.mono hsub) (E.cont_dv.mono hsub)
  let fN:=fun r:ℝ=>(actualGeneralPhysicalU B m α u nu E r)^2*r
  let fE:=fun r:ℝ=>((actualGeneralPhysicalD B m α u nu E r)^2+(actualSlope B m r)^2*(actualGeneralPhysicalU B m α u nu E r)^2)*r
  let LN:=fun r:ℝ=>(actualRadialTrial B m L r)^2*r
  let RN:=fun r:ℝ=>(actualRadialTrial B m E.v r)^2*r
  let LE:=fun r:ℝ=>actualRadialEnergy B m L DL r*r
  let RE:=fun r:ℝ=>actualRadialEnergy B m E.v E.dv r*r
  have hlN:EqOn LN fN (Ioo ra rs):=by
    intro r hr
    have h:=actual_general_radial_branch_values_left B hB m α u nu E hα hsmall r hr
    simp [LN,fN,h.1,L]
  have hlE:EqOn LE fE (Ioo ra rs):=by
    intro r hr
    have h:=actual_general_radial_branch_values_left B hB m α u nu E hα hsmall r hr
    simp [LE,fE,actualRadialEnergy,h.1,h.2,L,DL]
  have hrN:EqOn RN fN (Ioo rs rb):=by
    intro r hr
    have h:=actual_general_radial_branch_values_right B hB m α u nu E hα hsmall hu r hr
    simp [RN,fN,h.1]
  have hrE:EqOn RE fE (Ioo rs rb):=by
    intro r hr
    have h:=actual_general_radial_branch_values_right B hB m α u nu E hα hsmall hu r hr
    simp [RE,fE,actualRadialEnergy,h.1,h.2]
  have hnL:=actual_interval_integrable_interior ra rs hlR LN fN hlN hli.1
  have hnR:=actual_interval_integrable_interior rs rb hrR RN fN hrN hri.1
  have heL:=actual_interval_integrable_interior ra rs hlR LE fE hlE hli.2
  have heR:=actual_interval_integrable_interior rs rb hrR RE fE hrE hri.2
  have hL:=actual_radial_interval_norm_energy B m hB L DL α s hα hs.1 hd.1 hd.2.1 hd.2.2
  have hR:=actual_radial_interval_norm_energy B m hB E.v E.dv s u hsp hsu
    (fun x hx=>E.deriv_v x (hsub hx)) (E.cont_v.mono hsub) (E.cont_dv.mono hsub)
  have hc:=actual_general_cutoff_data m α hα hsmall
  have hzeroL:actualGroundBoundary m L α=0:=by simp [actualGroundBoundary,L,actualGeneralLeftV,hc.2.2.2.1]
  have hzeroR:actualGroundBoundary m E.v u=0:=by simp [actualGroundBoundary,E.outer]
  have hseam:actualGroundBoundary m L s=actualGroundBoundary m E.v s:=by
    simp [actualGroundBoundary,L,actualGeneralLeftV,s,hc.2.2.2.2]
  change (∫ r in ra..rs,LN r)=_ ∧ (∫ r in ra..rs,LE r)=_ at hL
  change (∫ r in rs..rb,RN r)=_ ∧ (∫ r in rs..rb,RE r)=_ at hR
  change (∫ r in ra..rb,fN r)=_ ∧ (∫ r in ra..rb,fE r)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals hnL hnR,
    ←actual_interval_integral_interior ra rs hlR LN fN hlN,
    ←actual_interval_integral_interior rs rb hrR RN fN hrN,
    ←intervalIntegral.integral_add_adjacent_intervals heL heR,
    ←actual_interval_integral_interior ra rs hlR LE fE hlE,
    ←actual_interval_integral_interior rs rb hrR RE fE hrE,
    hL.1,hR.1,hL.2,hR.2,hzeroL,hzeroR,hseam]
  unfold actualGeneralTrialN actualGeneralTrialQ actualEigenTwoBranchN actualEigenTwoBranchQ
  simp only [actualEigenCutoffN,actualEigenCutoffQ,L,DL,s,actualGeneralLeftV,actualGeneralLeftD,mul_one,mul_zero,add_zero,sub_zero]
  constructor <;> ring

#print axioms BaurAnnulus.actual_general_seam_gt
#print axioms BaurAnnulus.actual_general_profile_left
#print axioms BaurAnnulus.actual_general_profile_right
#print axioms BaurAnnulus.actual_general_profile_derivative
#print axioms BaurAnnulus.actual_general_physical_radial_derivative
#print axioms BaurAnnulus.actual_general_physical_radial_endpoints
#print axioms BaurAnnulus.actual_general_left_data
#print axioms BaurAnnulus.actual_general_radial_branch_values_left
#print axioms BaurAnnulus.actual_general_radial_branch_values_right
#print axioms BaurAnnulus.actual_general_physical_radial_integrals
end BaurAnnulus
