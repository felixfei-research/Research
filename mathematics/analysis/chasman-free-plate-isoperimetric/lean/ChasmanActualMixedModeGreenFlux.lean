import ChasmanActualFirstSeparatedSector

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 4500000

namespace ActualRegularBesselMode
variable {d:ℕ}{s τ c CJ CI:ℝ}(M:ActualRegularBesselMode d s τ c CJ CI)

def mixRho (u v r:ℝ):ℝ:=u*M.J r+v*M.I r
def mixA (u v r:ℝ):ℝ:=u*M.Jd r+v*M.Id r
def mixP (u v r:ℝ):ℝ:=u*M.Jdd r+v*M.Idd r
def mixQ (u v:ℝ)(r:ℝ):ℝ:=radialQ (M.mixRho u v) (M.mixA u v) r
def mixL (u v r:ℝ):ℝ:= -s*u*M.J r+(s+τ)*v*M.I r
def mixLD (u v r:ℝ):ℝ:= -s*u*M.Jd r+(s+τ)*v*M.Id r
def mixLDD (u v r:ℝ):ℝ:= -s*u*M.Jdd r+(s+τ)*v*M.Idd r

lemma mix_q_linear (u v r:ℝ):M.mixQ u v r=
    u*radialQ M.J M.Jd r+v*radialQ M.I M.Id r := by
  unfold mixQ mixRho mixA radialQ radialB
  simp only [div_eq_mul_inv]
  ring

lemma mix_radial_derivatives (u v:ℝ){r:ℝ}(hr:r∈Icc (0:ℝ) 1):
    HasDerivAt (M.mixRho u v) (M.mixA u v r) r ∧
      HasDerivAt (M.mixA u v) (M.mixP u v r) r := by
  exact ⟨((M.Jder r hr).const_mul u).add ((M.Ider r hr).const_mul v),
    ((M.Jdder r hr).const_mul u).add ((M.Idder r hr).const_mul v)⟩

lemma mix_laplace_derivatives (u v:ℝ){r:ℝ}(hr:r∈Icc (0:ℝ) 1):
    HasDerivAt (M.mixL u v) (M.mixLD u v r) r ∧
      HasDerivAt (M.mixLD u v) (M.mixLDD u v r) r := by
  exact ⟨((M.Jder r hr).const_mul (-s*u)).add ((M.Ider r hr).const_mul ((s+τ)*v)),
    ((M.Jdder r hr).const_mul (-s*u)).add ((M.Idder r hr).const_mul ((s+τ)*v))⟩

lemma mix_P_ODE (u v:ℝ){r:ℝ}(hr:r∈Ioc (0:ℝ) 1):
    M.mixP u v r=((d:ℝ)-1)*M.mixQ u v r+M.mixL u v r := by
  rw [mixP,M.JODE r hr,M.IODE r hr,M.mix_q_linear]
  unfold mixL
  ring

lemma mix_laplace_fourth (u v:ℝ){r:ℝ}(hr:r∈Ioc (0:ℝ) 1)
    {ω:ℝ}(hω:ω=s*(s+τ)):
    M.mixLDD u v r=((d:ℝ)-1)*radialQ (M.mixL u v) (M.mixLD u v) r+
      τ*M.mixL u v r+ω*M.mixRho u v r := by
  unfold mixLDD mixL mixLD mixRho
  rw [M.JODE r hr,M.IODE r hr,hω]
  unfold radialQ radialB
  simp only [div_eq_mul_inv]
  ring

lemma mix_rho_identity (u v:ℝ){r:ℝ}(hr:0<r):
    M.mixRho u v r=r*(M.mixA u v r+r*M.mixQ u v r):=by
  unfold mixQ radialQ radialB
  field_simp [hr.ne'] <;> ring

def mixedDensity (u v ω r:ℝ):ℝ:=
  density ((d:ℝ)-1) c τ ω (M.mixRho u v r) (M.mixA u v r)
    (M.mixA u v r+r*M.mixQ u v r) (M.mixQ u v r) (((d:ℝ)-1)*M.mixQ u v r+M.mixL u v r)

def mixedFlux (u v r:ℝ):ℝ:=
  r^(d-1)*(M.mixA u v r*M.mixL u v r-M.mixRho u v r*M.mixLD u v r+
    τ*M.mixRho u v r*M.mixA u v r)-(((d:ℝ)-1)-c)*r^d*(M.mixQ u v r)^2

private lemma mix_weighted_pow_derivative {n:ℕ}(hn:0<n){r:ℝ}(hr:0<r):
    HasDerivAt (fun t:ℝ=>t^n) ((n:ℝ)*r^n/r) r:=by
  convert (hasDerivAt_pow n r) using 1
  have H:n-1+1=n:=by omega
  have hp:r^n=r^(n-1)*r:=by rw [←pow_succ,H]
  rw [hp]
  field_simp [hr.ne'] <;> ring

/-- Arbitrary entire regular mixed coefficients: exact diagonal Green
identity, with neither a moment normalization nor shear assumed. -/
theorem mixed_flux_derivative (hd:2≤d)(u v:ℝ){r:ℝ}(hr:r∈Ioc (0:ℝ) 1)
    {ω:ℝ}(hω:ω=s*(s+τ)):
    HasDerivAt (M.mixedFlux u v) (r^(d-1)*M.mixedDensity u v ω r) r := by
  obtain ⟨Dρ,DA⟩:=M.mix_radial_derivatives u v ⟨hr.1.le,hr.2⟩
  obtain ⟨DL,DLD⟩:=M.mix_laplace_derivatives u v ⟨hr.1.le,hr.2⟩
  have Dq:HasDerivAt (M.mixQ u v) (-(M.mixP u v r+2*M.mixQ u v r)/r) r:=
    actual_radial_Q_derivative hr.1 Dρ DA
  have dm:0<d-1:=by omega
  have dd:0<d:=by omega
  have H:=((mix_weighted_pow_derivative dm hr.1).mul
    (((DA.mul DL).sub (Dρ.mul DLD)).add (((Dρ.mul DA).const_mul τ)))).sub
    (((mix_weighted_pow_derivative dd hr.1).const_mul (((d:ℝ)-1)-c)).mul (Dq.pow 2))
  convert H using 1
  · funext t
    unfold mixedFlux
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  · have hdm:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by simpa using Nat.cast_sub (R:=ℝ) (by omega : 1≤d)
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    norm_num
    rw [hdm]
    have Hpow:r^d=r^(d-1)*r:=by rw [← pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
    rw [Hpow,M.mix_laplace_fourth u v hr hω,M.mix_P_ODE u v hr]
    unfold radialQ radialB mixedDensity density reduced
    rw [M.mix_rho_identity u v hr.1]
    field_simp [hr.1.ne']
    <;> ring

lemma mixed_profiles_continuous (u v:ℝ):
    ContinuousOn (M.mixRho u v) (Icc (0:ℝ) 1) ∧
    ContinuousOn (M.mixA u v) (Icc (0:ℝ) 1) ∧
    ContinuousOn (M.mixQ u v) (Icc (0:ℝ) 1) ∧
    ContinuousOn (M.mixL u v) (Icc (0:ℝ) 1) ∧
    ContinuousOn (M.mixLD u v) (Icc (0:ℝ) 1):=by
  have hJ:ContinuousOn M.J (Icc (0:ℝ) 1):=fun r hr=>(M.Jder r hr).continuousAt.continuousWithinAt
  have hI:ContinuousOn M.I (Icc (0:ℝ) 1):=fun r hr=>(M.Ider r hr).continuousAt.continuousWithinAt
  have hJd:ContinuousOn M.Jd (Icc (0:ℝ) 1):=fun r hr=>(M.Jdder r hr).continuousAt.continuousWithinAt
  have hId:ContinuousOn M.Id (Icc (0:ℝ) 1):=fun r hr=>(M.Idder r hr).continuousAt.continuousWithinAt
  refine ⟨(continuousOn_const.mul hJ).add (continuousOn_const.mul hI),
    (continuousOn_const.mul hJd).add (continuousOn_const.mul hId),
    ?_,
    (continuousOn_const.mul hJ).add (continuousOn_const.mul hI),
    (continuousOn_const.mul hJd).add (continuousOn_const.mul hId)⟩
  exact ((continuousOn_const.mul M.Jqcont).add (continuousOn_const.mul M.Iqcont)).congr
    (fun r _=>M.mix_q_linear u v r)

lemma mixed_density_continuous (u v ω:ℝ):ContinuousOn (M.mixedDensity u v ω) (Icc (0:ℝ) 1):=by
  obtain ⟨hρ,hA,hq,hL,hLD⟩:=M.mixed_profiles_continuous u v
  have hP:ContinuousOn (fun r=>((d:ℝ)-1)*M.mixQ u v r+M.mixL u v r) (Icc (0:ℝ) 1):=(continuousOn_const.mul hq).add hL
  unfold mixedDensity density reduced
  exact (((hP.sub (continuousOn_const.mul hq)).pow 2).add
    (((continuousOn_const.mul (hq.pow 2)).add (continuousOn_const.mul
      ((hA.pow 2).add (continuousOn_const.mul ((hA.add (continuousOn_id.mul hq)).pow 2))))).sub
         (continuousOn_const.mul (hρ.pow 2))))

lemma mixed_flux_continuous (u v:ℝ):ContinuousOn (M.mixedFlux u v) (Icc (0:ℝ) 1):=by
  obtain ⟨hρ,hA,hq,hL,hLD⟩:=M.mixed_profiles_continuous u v
  unfold mixedFlux
  exact ((continuousOn_id.pow _).mul (((hA.mul hL).sub (hρ.mul hLD)).add
    ((continuousOn_const.mul hρ).mul hA))).sub
    ((continuousOn_const.mul (continuousOn_id.pow _)).mul (hq.pow 2))

theorem mixed_radial_flux_boundary (hd:2≤d)(u v:ℝ){ω:ℝ}(hω:ω=s*(s+τ)):
    (∫r in (0:ℝ)..1,r^(d-1)*M.mixedDensity u v ω r)=M.mixedFlux u v 1 := by
  have D:∀r∈Ioo (0:ℝ) 1,HasDerivAt (M.mixedFlux u v) (r^(d-1)*M.mixedDensity u v ω r) r:=
    fun r hr=>M.mixed_flux_derivative hd u v ⟨hr.1,hr.2.le⟩ hω
  have hI:IntervalIntegrable (fun r:ℝ=>r^(d-1)*M.mixedDensity u v ω r) volume 0 1:=
    (continuousOn_id.pow _ |>.mul (M.mixed_density_continuous u v ω)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (M.mixed_flux_continuous u v) D hI]
  have hzero:M.mixedFlux u v 0=0:=by
    unfold mixedFlux
    simp [zero_pow (show d-1≠0 by omega),zero_pow (show d≠0 by omega)]
  rw [hzero,sub_zero]

/-- Exact arbitrary-coefficient physical quadratic deficit, not using
any moment or shear boundary condition. -/
theorem mixed_ball_combined_boundary (hd:2≤d)(u v:ℝ)
    {σ ω:ℝ}(hσ:c=((d:ℝ)-1)*σ)(hω:ω=s*(s+τ)):
    (∫x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω
      (M.mixRho u v) (M.mixA u v) (M.mixP u v) x)=
      ((d:ℝ)*actualBallVolume d)*M.mixedFlux u v 1 := by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let f:ℝ→ℝ:=fun r=>M.mixedDensity u v ω (max 0 (min 1 r))
  have hf:Continuous f:=(M.mixed_density_continuous u v ω).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun r=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have hEq:(fun x=>trialCombinedPhysicalDensity σ τ ω (M.mixRho u v) (M.mixA u v) (M.mixP u v) x)
    =ᵐ[volume.restrict (actualOriginBall d)] (fun x=>f (actualRadius x)):=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d),actual_pos_radius_ae
      (volume.restrict (actualOriginBall d)) (0:Fin d→ℝ)] with x hx hr
    have h1:actualRadius (x-0)<1:=hx
    rw [sub_zero] at hr h1
    rw [actual_trial_combined_density_eq σ τ ω _ _ _ x hr,←hσ]
    simp only [f,min_eq_right h1.le,max_eq_right hr.le,mixedDensity]
    have E:M.mixRho u v (actualRadius x)/actualRadius x=
      M.mixA u v (actualRadius x)+actualRadius x*M.mixQ u v (actualRadius x):=by
      rw [M.mix_rho_identity u v hr,mul_div_cancel_left₀ _ hr.ne']
    rw [E,M.mix_P_ODE u v ⟨hr,h1.le⟩]
    rfl
  rw [integral_congr_ae hEq,actual_radial_ball_integral (by omega:0<d) f hf.measurable]
  have hEq':(∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*f r)=
    ∫r in Ioc (0:ℝ) 1,((d:ℝ)*actualBallVolume d)*(r^(d-1)*M.mixedDensity u v ω r):=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold actualRadialDensity f
    simp only [min_eq_right hr.2,max_eq_right hr.1.le]
    ring
  rw [hEq',←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    M.mixed_radial_flux_boundary hd u v hω]

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.mixed_ball_combined_boundary
end
end ChasmanFreePlate
