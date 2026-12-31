import BaurGeneralPhysicalTrialMinmax

/-! The all-n annular side of the theorem, including area one,
actual physical weak-Dirichlet n-plane and the strict spectral
upper comparison. Standard regular ODE families and spectral form
resolution remain explicit; the sorted disk eigenvalue link is
separate from the constructed annular proof. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal Topology NNReal
namespace BaurAnnulus

def actualGeneralFamily (n:ℕ) (B:ℝ) (hB:0<B) (beta:ℝ) (A:ActualGeneralRadialBranchFamily n beta)
    (α:ℝ) (hα:0<α) (hsmall:α≤1/2) (hu:1≤beta+α):
    ActualGenericRadialFamily n (actualRadius B α) (actualRadius B (beta+α)) where
  seam i:=actualRadius B (actualGeneralCutoffSeam i α)
  profile i:=actualGeneralCompactRadial B hB i α (beta+α) (A.nu i (beta+α)) (A.eig i α) hα hsmall hu

theorem actual_general_family_mass_energy (n:ℕ) (B:ℝ) (hB:0<B) (beta:ℝ) (A:ActualGeneralRadialBranchFamily n beta)
    (α:ℝ) (hα:0<α) (hsmall:α≤1/2) (hu:1≤beta+α) (i:Fin n):
    let F:=actualGeneralFamily n B hB beta A α hα hsmall hu
    actualGenericFamilyMass F i=2*Real.pi*((2/B)^(i:ℕ)/B)*actualGeneralTrialN i α (beta+α) (A.nu i (beta+α)) (A.eig i α) ∧
    actualGenericFamilyEnergy B F i=2*Real.pi*((2/B)^(i:ℕ)/B)*
      (B*actualGeneralTrialN i α (beta+α) (A.nu i (beta+α)) (A.eig i α)+
        2*B*actualGeneralTrialQ i α (beta+α) (A.nu i (beta+α)) (A.eig i α)):=by
  exact actual_general_plane_mass_energy B hB i α (beta+α) (A.nu i (beta+α)) (A.eig i α) hα hsmall hu

theorem actual_general_physical_trials_below_original (n:ℕ) (hn:3≤n) (B:ℝ) (hB:0<B)
    (beta:ℝ) (hβ:(n:ℝ)≤beta) (A:ActualGeneralRadialBranchFamily n beta):
    ∀ᶠ α in 𝓝[>] (0:ℝ),ActualGenericStrictTrialUpper B n (actualRadius B α) (actualRadius B (beta+α))
      (B+2*B*A.nu (n-1) beta):=by
  have hn':(3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hαhalf:∀ᶠ α in 𝓝[>] (0:ℝ),α<1/2:=
    (show Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hαhalf,A.regular_bounds,
    actual_general_branch_trials_below_original n hn beta hβ A] with α (hα:0<α) hsmall hb htrial
  have hu:1≤beta+α:=by linarith
  let F:=actualGeneralFamily n B hB beta A α hα hsmall.le hu
  have hN(i:Fin n):0<actualGeneralTrialN i α (beta+α) (A.nu i (beta+α)) (A.eig i α):=by
    have ht:=actual_general_trial_mass_bound i α (beta+α) (A.nu i (beta+α)) A.r A.t A.c A.W
      (A.eig i α) hα hsmall.le A.r_ge A.rt (A.t_le.trans (by linarith))
      A.c_pos A.W_pos (hb i i.isLt).1 (A.weight_lower i i.isLt)
    exact ht.1.trans_le ht.2
  have hK(i:Fin n):0<2*Real.pi*((2/B)^(i:ℕ)/B):=by positivity
  have hPos(i:Fin n):0<actualGenericFamilyMass F i:=by
    rw [(actual_general_family_mass_energy n B hB beta A α hα hsmall.le hu i).1]
    exact mul_pos (hK i) (hN i)
  have hBound(i:Fin n):actualGenericFamilyEnergy B F i<
      (B+2*B*A.nu (n-1) beta)*actualGenericFamilyMass F i:=by
    have q:=htrial i i.isLt
    unfold actualGeneralTrialRayleigh at q
    have q':= (div_lt_iff₀ (hN i)).mp q
    rw [(actual_general_family_mass_energy n B hB beta A α hα hsmall.le hu i).1,
      (actual_general_family_mass_energy n B hB beta A α hα hsmall.le hu i).2]
    have q'' :=mul_lt_mul_of_pos_left q' (show 0<2*B by positivity)
    have q''' :=mul_lt_mul_of_pos_left q'' (hK i)
    linarith
  exact actual_generic_family_strict_trial B F (actual_radius_positive B α hB hα)
    (actual_radius_monotone B hB (by linarith)) _ hPos hBound

theorem actual_general_annular_spectral_upper (n:ℕ) (hn:3≤n) (B:ℝ) (hB:0<B)
    (beta:ℝ) (hβ:(n:ℝ)≤beta) (A:ActualGeneralRadialBranchFamily n beta):
    ∀ᶠ α in 𝓝[>] (0:ℝ),∀ S:ActualGenericAnnularSpectralForm B (actualRadius B α) (actualRadius B (beta+α)),
      S.lam (n-1)<B+2*B*A.nu (n-1) beta:=by
  filter_upwards [actual_general_physical_trials_below_original n hn B hB beta hβ A] with α htr
  exact fun S=>actual_generic_spectral_upper_from_trial B S (by omega) _ htr

theorem actual_generic_annular_area (l u:ℝ) (hl:0≤l) (hlu:l≤u):
    (volume:Measure ℂ).real (actualAnnulus l u)=Real.pi*(u^2-l^2):=by
  have h:=actual_plane_norm_real l u hl 0 (fun _=>1)
  have hc:(fun z:ℂ=>‖actualPlaneMode 0 (fun _=>((1:ℝ):ℂ)) z‖^2)=(fun _=>(1:ℝ)):=by
    funext z
    simp [actualPlaneMode,actualAngularPhase]
  simp only [Nat.cast_zero] at h
  rw [hc] at h
  simp only [one_pow,one_mul,MeasureTheory.integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at h
  change (volume:Measure ℂ).real (actualAnnulus l u)=_ at h
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlu,integral_id] at h
  rw [h]
  ring

theorem actual_general_scaled_annular_area (B:ℝ) (hB:0<B) (beta α:ℝ) (hβ:0≤beta) (hα:0≤α):
    (volume:Measure ℂ).real (actualAnnulus (actualRadius B α) (actualRadius B (beta+α)))=2*Real.pi*beta/B:=by
  rw [actual_generic_annular_area (actualRadius B α) (actualRadius B (beta+α)) (show 0≤actualRadius B α from Real.sqrt_nonneg _) (actual_radius_monotone B hB (by linarith))]
  have h1:(actualRadius B α)^2=2*α/B:=by unfold actualRadius; rw [Real.sq_sqrt (by positivity)]
  have h2:(actualRadius B (beta+α))^2=2*(beta+α)/B:=by unfold actualRadius; rw [Real.sq_sqrt (by positivity)]
  rw [h1,h2]
  ring

theorem actual_general_annular_unit_area (B:ℝ) (hB:0<B) (α:ℝ) (hα:0≤α):
    (volume:Measure ℂ).real (actualAnnulus (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)))=1:=by
  rw [actual_general_scaled_annular_area B hB _ α (by positivity) hα]
  field_simp [hB.ne',Real.pi_ne_zero]

def actualGeneralDiskDomain (B beta:ℝ):Set ℂ:=Metric.ball 0 (actualRadius B beta)

theorem actual_general_disk_area (B:ℝ) (hB:0<B) (beta:ℝ) (hβ:0<beta):
    (volume:Measure ℂ).real (actualGeneralDiskDomain B beta)=2*Real.pi*beta/B:=by
  have hR:=actual_radius_positive B beta hB hβ
  have hset:actualAnnulus 0 (actualRadius B beta)=ᵐ[volume] actualGeneralDiskDomain B beta:=by
    filter_upwards [actual_plane_norm_seam_null 0] with z hz
    change (‖z‖∈Ioo 0 (actualRadius B beta))= (z∈Metric.ball 0 (actualRadius B beta))
    simp only [mem_Ioo,Metric.mem_ball,dist_zero_right]
    have h:0<‖z‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    simp [h]
  have ha:=actual_generic_annular_area 0 (actualRadius B beta) le_rfl hR.le
  rw [measureReal_def,←measure_congr hset,←measureReal_def,ha]
  have h2:(actualRadius B beta)^2=2*beta/B:=by unfold actualRadius;rw [Real.sq_sqrt (by positivity)]
  rw [h2]
  ring

theorem actual_general_disk_unit_area (B:ℝ) (hB:0<B):
    (volume:Measure ℂ).real (actualGeneralDiskDomain B (B/(2*Real.pi)))=1:=by
  rw [actual_general_disk_area B hB _ (by positivity)]
  field_simp [hB.ne',Real.pi_ne_zero]

/-- All-n physical annular comparison relative to the sorted disk
eigenvalue (the separate regular disk spectrum theorem). No asserted
annular variational inequality or asymptotic gain is among the
premises. -/
theorem actual_general_baur_counterexample_relative_sorted_disk (n:ℕ) (hn:3≤n) (B:ℝ)
    (hB:0<B) (hfield:(2*Real.pi)*(n:ℝ)≤B)
    (A:ActualGeneralRadialBranchFamily n (B/(2*Real.pi))) (ellDisk:ℝ)
    (hDisk:ellDisk=B+2*B*A.nu (n-1) (B/(2*Real.pi))):
    ∀ᶠ α in 𝓝[>] (0:ℝ),∀ S:ActualGenericAnnularSpectralForm B (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)),
      (volume:Measure ℂ).real (actualAnnulus (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)))=1∧
      (volume:Measure ℂ).real (actualGeneralDiskDomain B (B/(2*Real.pi)))=1∧S.lam (n-1)<ellDisk:=by
  have hβ:(n:ℝ)≤B/(2*Real.pi):=(le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hfield)
  filter_upwards [self_mem_nhdsWithin,actual_general_annular_spectral_upper n hn B hB _ hβ A] with α (hα:0<α) hS
  intro S
  exact ⟨actual_general_annular_unit_area B hB α hα.le,actual_general_disk_unit_area B hB,hDisk ▸ hS S⟩

#print axioms BaurAnnulus.actual_general_family_mass_energy
#print axioms BaurAnnulus.actual_general_physical_trials_below_original
#print axioms BaurAnnulus.actual_general_annular_spectral_upper
#print axioms BaurAnnulus.actual_generic_annular_area
#print axioms BaurAnnulus.actual_general_scaled_annular_area
#print axioms BaurAnnulus.actual_general_annular_unit_area
#print axioms BaurAnnulus.actual_general_disk_area
#print axioms BaurAnnulus.actual_general_disk_unit_area
#print axioms BaurAnnulus.actual_general_baur_counterexample_relative_sorted_disk
end BaurAnnulus
