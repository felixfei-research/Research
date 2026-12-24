import LiebActualPhysicalTubeAngle

/-! Actual global cutoff jet. The fixed linear relative-position maps give
the genuine radius-squared jet; the derivative of the normalized smooth
transition has compact support in [0,1]. The resulting uniform bound is
C/ell on the physical tube R<=2ell and zero outside. -/
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "P" => Position (d+1)

def actualRadiusSqJet (i : I) (x : X) : ℝ :=
  ∑ k,2*inner ℝ (actualPhysicalRelativeCLM k x)
    (actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2))

theorem actual_radius_sq_cartesian_jet (i : I) (Y : Fin N→E) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>actualPhysicalRadiusSq (i.1.insertNth (i.2.insertNth s z) Y))
      (actualRadiusSqJet i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  unfold actualPhysicalRadiusSq actualRadiusSqJet
  simpa only [Finset.sum_apply,Function.comp_apply] using (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>
    (((actualPhysicalRelativeCLM k).hasFDerivAt.comp_hasDerivAt t
      (actual_particle_coordinate_path_derivative i.1 i.2 Y z t)).norm_sq)))

theorem actual_radius_sq_jet_continuous (i : I) : Continuous (actualRadiusSqJet i) := by
  unfold actualRadiusSqJet
  exact continuous_finset_sum _ (fun k _=>continuous_const.mul
    ((actualPhysicalRelativeCLM k).continuous.inner continuous_const))

def actualRadiusJetConstant (n m : ℕ) : ℝ :=
  ∑ i : Fin (n+1)×Fin (m+1),∑ k,‖actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2)‖

theorem actual_radius_jet_constant_nonnegative : 0≤actualRadiusJetConstant N d :=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem actual_relative_norm_le_radius (k : Fin (N+1)) (x : X) :
    ‖actualPhysicalRelativeCLM k x‖≤actualPhysicalConfigRadius x := by
  apply (sq_le_sq₀ (norm_nonneg _) (actual_physical_radius_nonnegative x)).mp
  rw [← actual_physical_radius_sq_eq,actualPhysicalRadiusSq]
  exact Finset.single_le_sum (f:=fun j=>‖actualPhysicalRelativeCLM j x‖^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ k)

theorem actual_radius_sq_jet_bound (i : I) (x : X) :
    |actualRadiusSqJet i x|≤2*actualPhysicalConfigRadius x*actualRadiusJetConstant N d := by
  have hR := actual_physical_radius_nonnegative x
  unfold actualRadiusSqJet
  calc
    |∑ k,2*inner ℝ (actualPhysicalRelativeCLM k x)
        (actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2))|≤
      ∑ k,|2*inner ℝ (actualPhysicalRelativeCLM k x)
        (actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2))| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ k,(2*actualPhysicalConfigRadius x)*‖actualPhysicalRelativeCLM k
        (actualParticleCoordinateDirection i.1 i.2)‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have h := abs_real_inner_le_norm (actualPhysicalRelativeCLM k x)
        (actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2))
      have h' := mul_le_mul_of_nonneg_right (actual_relative_norm_le_radius k x)
        (norm_nonneg (actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2)))
      calc
        _≤2*(‖actualPhysicalRelativeCLM k x‖*‖actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2)‖) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
        _≤2*(actualPhysicalConfigRadius x*‖actualPhysicalRelativeCLM k (actualParticleCoordinateDirection i.1 i.2)‖) :=
          mul_le_mul_of_nonneg_left h' (by norm_num)
        _=_ := by ring
    _=2*actualPhysicalConfigRadius x*(∑ k,‖actualPhysicalRelativeCLM k
        (actualParticleCoordinateDirection i.1 i.2)‖) := by rw [Finset.mul_sum]
    _≤_ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold actualRadiusJetConstant
      exact Finset.single_le_sum (f:=fun j : I=>∑ k,‖actualPhysicalRelativeCLM k
        (actualParticleCoordinateDirection j.1 j.2)‖) (fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _)
        (Finset.mem_univ i)

theorem actual_smooth_transition_deriv_zero_outside (t : ℝ) (ht : t<0 ∨ 1<t) :
    deriv Real.smoothTransition t=0 := by
  rcases ht with h|h
  · exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with u hu; exact Real.smoothTransition.zero_of_nonpos hu.le)).deriv
  · exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h] with u hu; exact Real.smoothTransition.one_of_one_le hu.le)).deriv

theorem actual_smooth_transition_deriv_continuous : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)

theorem actual_smooth_transition_deriv_bound :
    ∃ M : ℝ,0≤M ∧ ∀ t,|deriv Real.smoothTransition t|≤M := by
  have hcs : HasCompactSupport (deriv Real.smoothTransition) := by
    apply HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    intro t ht
    exact actual_smooth_transition_deriv_zero_outside t (by
      simp only [mem_Icc,not_and_or,not_le] at ht; exact ht)
  obtain ⟨M,hM⟩ := hcs.exists_bound_of_continuous actual_smooth_transition_deriv_continuous
  exact ⟨M,(norm_nonneg _).trans (hM 0),fun t=>by simpa [Real.norm_eq_abs] using hM t⟩

def actualTubeAngleJet (ell : ℝ) (i : I) (x : X) : ℝ :=
  Real.pi/2*deriv Real.smoothTransition ((actualPhysicalRadiusSq x/ell^2-1)/3)*
    (actualRadiusSqJet i x/ell^2/3)

theorem actual_tube_angle_cartesian_jet (ell : ℝ) (i : I) (Y : Fin N→E) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>actualPhysicalTubeAngle ell (i.1.insertNth (i.2.insertNth s z) Y))
      (actualTubeAngleJet ell i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  have h := (((actual_radius_sq_cartesian_jet i Y z t).div_const (ell^2)).sub_const 1).div_const 3
  have hg := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) ((actualPhysicalRadiusSq (i.1.insertNth (i.2.insertNth t z) Y)/ell^2-1)/3)).hasDerivAt
  have h' := (hg.comp t h).const_mul (Real.pi/2)
  simpa only [actualPhysicalTubeAngle,actualTubeAngleJet,Function.comp_apply,mul_assoc] using h'

theorem actual_tube_angle_jet_continuous (ell : ℝ) (i : I) :
    Continuous (actualTubeAngleJet ell i) := by
  unfold actualTubeAngleJet
  exact (continuous_const.mul (actual_smooth_transition_deriv_continuous.comp
    (((actual_physical_radius_sq_smooth.continuous.div_const _).sub continuous_const).div_const _))).mul
    (((actual_radius_sq_jet_continuous i).div_const _).div_const _)

theorem actual_tube_angle_jet_zero_outside (ell : ℝ) (hℓ : 0<ell) (i : I) (x : X)
    (h : 2*ell<actualPhysicalConfigRadius x) : actualTubeAngleJet ell i x=0 := by
  have hs := (sq_lt_sq₀ (by positivity : 0≤2*ell) (actual_physical_radius_nonnegative x)).mpr h
  have hb : 4<actualPhysicalRadiusSq x/ell^2 := by
    rw [actual_physical_radius_sq_eq]
    exact (lt_div_iff₀ (sq_pos_of_pos hℓ)).mpr (by nlinarith only [hs])
  unfold actualTubeAngleJet
  rw [actual_smooth_transition_deriv_zero_outside _ (Or.inr (by linarith)),mul_zero,zero_mul]

theorem actual_tube_angle_jet_uniform_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (ell : ℝ) (hℓ : 0<ell) (i : I) (x : X),
      |actualTubeAngleJet ell i x|≤C/ell := by
  obtain ⟨M,hM,hB⟩ := actual_smooth_transition_deriv_bound
  let C := (Real.pi/2)*M*4*actualRadiusJetConstant N d/3
  have hK := actual_radius_jet_constant_nonnegative (N:=N) (d:=d)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ell hℓ i x
  by_cases hx : 2*ell<actualPhysicalConfigRadius x
  · rw [actual_tube_angle_jet_zero_outside ell hℓ i x hx,abs_zero]
    positivity
  · have hR : actualPhysicalConfigRadius x≤2*ell := le_of_not_gt hx
    have hJ : |actualRadiusSqJet i x|≤4*ell*actualRadiusJetConstant N d := by
      apply (actual_radius_sq_jet_bound i x).trans
      nlinarith only [mul_le_mul_of_nonneg_right hR hK]
    unfold actualTubeAngleJet
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤Real.pi/2),abs_div,abs_div,
      abs_of_nonneg (sq_nonneg ell),abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    calc
      _≤(Real.pi/2)*M*((4*ell*actualRadiusJetConstant N d)/ell^2/3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (by positivity))
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hJ (sq_nonneg _)) (by norm_num))
          (by positivity) (by positivity)
      _=C/ell := by unfold C; field_simp [hℓ.ne']

#print axioms actual_radius_sq_cartesian_jet
#print axioms actual_radius_sq_jet_continuous
#print axioms actual_radius_jet_constant_nonnegative
#print axioms actual_relative_norm_le_radius
#print axioms actual_radius_sq_jet_bound
#print axioms actual_smooth_transition_deriv_zero_outside
#print axioms actual_smooth_transition_deriv_continuous
#print axioms actual_smooth_transition_deriv_bound
#print axioms actual_tube_angle_cartesian_jet
#print axioms actual_tube_angle_jet_continuous
#print axioms actual_tube_angle_jet_zero_outside
#print axioms actual_tube_angle_jet_uniform_bound
end LiebFiniteSpinSewing
