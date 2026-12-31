import BaurActualRadialIntervals

/-! Exact original logarithmic and reciprocal profiles, with the
real r-variable norm and magnetic energy. For m=0 integration
is literally split at r=sqrt(2/B), where both profiles agree. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualProfile (eta:ℝ→ℝ) (x:ℝ):ℝ:=h x*eta x
def actualProfileD (eta deta:ℝ→ℝ) (x:ℝ):ℝ:=hprime*eta x+h x*deta x

def actualBranchNorm (B:ℝ) (m:ℕ) (eta:ℝ→ℝ) (l u:ℝ):ℝ:=
   ∫ r in actualRadius B l..actualRadius B u,(actualRadialTrial B m (actualProfile eta) r)^2*r
def actualBranchEnergy (B:ℝ) (m:ℕ) (eta deta:ℝ→ℝ) (l u:ℝ):ℝ:=
   ∫ r in actualRadius B l..actualRadius B u,actualRadialEnergy B m (actualProfile eta) (actualProfileD eta deta) r*r

def actualExplicitRadialNorm (B:ℝ) (m:ℕ):ℝ:=
  if m=0 then actualBranchNorm B 0 logEta a 1+actualBranchNorm B 0 (fun _=>1) 1 b
  else actualBranchNorm B m etaTail a b
def actualExplicitRadialEnergy (B:ℝ) (m:ℕ):ℝ:=
  if m=0 then actualBranchEnergy B 0 logEta logD a 1+actualBranchEnergy B 0 (fun _=>1) (fun _=>0) 1 b
  else actualBranchEnergy B m etaTail tailD a b

theorem actual_branch_norm_energy (B:ℝ) (m:ℕ) (hB:0<B) (eta deta:ℝ→ℝ) (l u:ℝ)
    (hl:0<l) (hlu:l≤u) (he:∀ x∈Icc l u,HasDerivAt eta (deta x) x)
    (hec:ContinuousOn eta (Icc l u)) (hdc:ContinuousOn deta (Icc l u)):
    actualBranchNorm B m eta l u=((2/B)^m/B)*(∫ x in l..u,nDensity m eta x) ∧
    actualBranchEnergy B m eta deta l u=((2/B)^m/B)*
      (B*(∫ x in l..u,nDensity m eta x)+2*B*(∫ x in l..u,qDensity m eta deta x)+
        B*(actualGroundBoundary m (actualProfile eta) u-actualGroundBoundary m (actualProfile eta) l)):=by
  apply actual_radial_interval_norm_energy B m hB _ _ l u hl hlu
    (fun x hx=>physical_trial_product_derivative eta deta x (he x hx))
  · exact h_continuous.continuousOn.mul hec
  · exact (continuousOn_const.mul hec).add (h_continuous.continuousOn.mul hdc)

theorem actual_explicit_tail_energy_norm (B:ℝ) (hB:0<B) (m:ℕ) (hm:m≠0):
    actualExplicitRadialNorm B m=((2/B)^m/B)*(∫ x in Icc a b,nDensity m etaTail x) ∧
    actualExplicitRadialEnergy B m=((2/B)^m/B)*
      (B*(∫ x in Icc a b,nDensity m etaTail x)+2*B*(∫ x in Icc a b,qDensity m etaTail tailD x)):=by
  have hab:a≤b:=by linarith [a_lt_one,b_bounds.1]
  have hdc:ContinuousOn tailD (Icc a b):=continuousOn_const.div (continuousOn_id.pow 2)
    (fun x hx=>(pow_pos (a_pos.trans_le hx.1) 2).ne')
  have he:=actual_branch_norm_energy B m hB etaTail tailD a b a_pos hab
    (fun x hx=>physical_tail_derivative x (a_pos.trans_le hx.1)) (etaTail_continuousOn a_pos) hdc
  simp only [actualExplicitRadialNorm,actualExplicitRadialEnergy,if_neg hm]
  have hbz:actualGroundBoundary m (actualProfile etaTail) b=0:=by
    simp [actualGroundBoundary,actualProfile,physical_h_endpoint]
  have haz:actualGroundBoundary m (actualProfile etaTail) a=0:=by
    simp [actualGroundBoundary,actualProfile,physical_tail_endpoint]
  rw [hbz,haz,sub_self,mul_zero,add_zero,intervalIntegral.integral_of_le hab,
    ←integral_Icc_eq_integral_Ioc] at he
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc] at he
  exact he

theorem actual_explicit_log_energy_norm (B:ℝ) (hB:0<B):
    actualExplicitRadialNorm B 0=((2/B)^0/B)*(∫ x in Icc a b,nDensity 0 eta0 x) ∧
    actualExplicitRadialEnergy B 0=((2/B)^0/B)*
      (B*(∫ x in Icc a b,nDensity 0 eta0 x)+2*B*
          ((∫ x in a..1,qDensity 0 logEta logD x)+(∫ x in 1..b,qDensity 0 (fun _=>1) (fun _=>0) x))) :=by
  have ha:a≤1:=a_lt_one.le
  have hb:1≤b:=by linarith [b_bounds.1]
  have hec:ContinuousOn logEta (Icc a 1):=((continuous_id.continuousOn.div_const a).log
       (fun x hx=>(div_pos (a_pos.trans_le hx.1) a_pos).ne')).div_const L
  have hdc:ContinuousOn logD (Icc a 1):=continuousOn_const.div
      (continuousOn_id.mul continuousOn_const) (fun x hx=>(mul_pos (a_pos.trans_le hx.1) L_pos).ne')
  have hleft:=actual_branch_norm_energy B 0 hB logEta logD a 1 a_pos ha
    (fun x hx=>physical_log_cutoff_derivative x (a_pos.trans_le hx.1)) hec hdc
  have hright:=actual_branch_norm_energy B 0 hB (fun _=>1) (fun _=>0) 1 b one_pos hb
    (fun x _=>hasDerivAt_const x (1:ℝ)) continuousOn_const continuousOn_const
  have hs:=physical_qn_and_mass_splits.1
  rw [intervalIntegral.integral_of_le (ha.trans hb),←integral_Icc_eq_integral_Ioc] at hs
  have hzeroa:actualGroundBoundary 0 (actualProfile logEta) a=0:=by
    simp [actualGroundBoundary,actualProfile,physical_log_endpoint_a]
  have hzerob:actualGroundBoundary 0 (actualProfile (fun _=>1)) b=0:=by
    simp [actualGroundBoundary,actualProfile,physical_h_endpoint]
  have hglue:actualGroundBoundary 0 (actualProfile logEta) 1=
      actualGroundBoundary 0 (actualProfile (fun _=>1)) 1:=by simp [actualGroundBoundary,actualProfile,physical_log_endpoint_one]
  change actualBranchNorm B 0 logEta a 1 + actualBranchNorm B 0 (fun _=>1) 1 b = _ ∧
    actualBranchEnergy B 0 logEta logD a 1 +
      actualBranchEnergy B 0 (fun _=>1) (fun _=>0) 1 b = _
  constructor
  · rw [hleft.1,hright.1,←mul_add,hs]
  · rw [hleft.2,hright.2,hzeroa,hzerob,hglue,←hs]
    ring

theorem actual_explicit_physical_radial_strict (B:ℝ) (hB:0<B):
    ∀ m:Fin 3,0<actualExplicitRadialNorm B m ∧
      actualExplicitRadialEnergy B m<3*B*actualExplicitRadialNorm B m:=by
  intro m
  fin_cases m
  · have hE:=actual_explicit_log_energy_norm B hB
    have hN:=physical_trial_norm_lower 0 eta0 1 (by norm_num)
       (fun x hx=>by rw [eta0_middle hx]) (eta0_continuousOn a_pos)
    have hQ:=physical_log_trial_negative
    have hp:(0:ℝ)<((2/B)^0/B):=by positivity
    change 0<actualExplicitRadialNorm B 0 ∧ actualExplicitRadialEnergy B 0<3*B*actualExplicitRadialNorm B 0
    rw [hE.1,hE.2]
    refine ⟨mul_pos hp (by linarith),?_⟩
    have he:=mul_lt_mul_of_pos_left (show B*(∫ x in Icc a b,nDensity 0 eta0 x)+2*B*
       ((∫ x in a..1,qDensity 0 logEta logD x)+(∫ x in 1..b,qDensity 0 (fun _=>1) (fun _=>0) x))<
       3*B*(∫ x in Icc a b,nDensity 0 eta0 x) by nlinarith) hp
    convert he using 1 <;> ring
  · have hE:=actual_explicit_tail_energy_norm B hB 1 (by decide)
    have hN:=physical_trial_norm_lower 1 etaTail (1/2) (by norm_num)
       (fun x hx=>etaTail_middle hx) (etaTail_continuousOn a_pos)
    have hQ:=physical_tail_trial_1_2_negative.1
    have hp:(0:ℝ)<((2/B)^1/B):=by positivity
    change 0<actualExplicitRadialNorm B 1 ∧ actualExplicitRadialEnergy B 1<3*B*actualExplicitRadialNorm B 1
    rw [hE.1,hE.2]
    refine ⟨mul_pos hp (by linarith),?_⟩
    have he:=mul_lt_mul_of_pos_left (show B*(∫ x in Icc a b,nDensity 1 etaTail x)+2*B*(∫ x in Icc a b,qDensity 1 etaTail tailD x)<
       3*B*(∫ x in Icc a b,nDensity 1 etaTail x) by nlinarith) hp
    convert he using 1 <;> ring
  · have hE:=actual_explicit_tail_energy_norm B hB 2 (by decide)
    have hN:=physical_trial_norm_lower 2 etaTail (1/2) (by norm_num)
       (fun x hx=>etaTail_middle hx) (etaTail_continuousOn a_pos)
    have hQ:=physical_tail_trial_1_2_negative.2
    have hp:(0:ℝ)<((2/B)^2/B):=by positivity
    change 0<actualExplicitRadialNorm B 2 ∧ actualExplicitRadialEnergy B 2<3*B*actualExplicitRadialNorm B 2
    rw [hE.1,hE.2]
    refine ⟨mul_pos hp (by linarith),?_⟩
    have he:=mul_lt_mul_of_pos_left (show B*(∫ x in Icc a b,nDensity 2 etaTail x)+2*B*(∫ x in Icc a b,qDensity 2 etaTail tailD x)<
       3*B*(∫ x in Icc a b,nDensity 2 etaTail x) by nlinarith) hp
    convert he using 1 <;> ring

#print axioms BaurAnnulus.actual_branch_norm_energy
#print axioms BaurAnnulus.actual_explicit_tail_energy_norm
#print axioms BaurAnnulus.actual_explicit_log_energy_norm
#print axioms BaurAnnulus.actual_explicit_physical_radial_strict
end BaurAnnulus
