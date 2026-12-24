import LiebActualJointHilbertMultiplier

/-! At strictly positive limiting radius, the actual smooth
configuration tube angle and its Cartesian derivative are jointly
continuous and uniformly bounded in the required multipliers. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_tube_angle_radius_limit (ell : ℕ→ℝ) (ell0 : ℝ)
    (h0 : 0<ell0) (h : Tendsto ell atTop (𝓝 ell0)) (x:X) :
    Tendsto (fun n=>actualPhysicalTubeAngle (ell n) x) atTop (𝓝 (actualPhysicalTubeAngle ell0 x)) := by
  have hQ := (((tendsto_const_nhds (x:=actualPhysicalRadiusSq x)).div (h.pow 2)
    (pow_ne_zero _ h0.ne')).sub_const 1).div_const 3
  exact ((Real.smoothTransition.contDiff (n:=1)).continuous.tendsto _ |>.comp hQ).const_mul (Real.pi/2)

theorem actual_tube_jet_radius_limit (ell : ℕ→ℝ) (ell0 : ℝ)
    (h0 : 0<ell0) (h : Tendsto ell atTop (𝓝 ell0)) (i:I) (x:X) :
    Tendsto (fun n=>actualTubeAngleJet (ell n) i x) atTop (𝓝 (actualTubeAngleJet ell0 i x)) := by
  have hQ := (((tendsto_const_nhds (x:=actualPhysicalRadiusSq x)).div (h.pow 2)
    (pow_ne_zero _ h0.ne')).sub_const 1).div_const 3
  have hd := ((tendsto_const_nhds (x:=actualRadiusSqJet i x)).div (h.pow 2)
    (pow_ne_zero _ h0.ne')).div_const 3
  exact (((actual_smooth_transition_deriv_continuous.tendsto _).comp hQ).const_mul (Real.pi/2)).mul hd

theorem actual_tube_positive_radius_coeff_data (ell : ℕ→ℝ) (ell0 a : ℝ)
    (ha : 0<a) (hLo : ∀ n,a≤ell n) (hLo0 : a≤ell0) (h : Tendsto ell atTop (𝓝 ell0)) (i:I) :
    let C n (x:X) := Real.cos (actualPhysicalTubeAngle (ell n) x)
    let C0 (x:X) := Real.cos (actualPhysicalTubeAngle ell0 x)
    let S n (x:X) := 1-Real.sin (actualPhysicalTubeAngle (ell n) x)
    let S0 (x:X) := 1-Real.sin (actualPhysicalTubeAngle ell0 x)
    let DC n (x:X) := Real.sin (actualPhysicalTubeAngle (ell n) x)*actualTubeAngleJet (ell n) i x
    let DC0 (x:X) := Real.sin (actualPhysicalTubeAngle ell0 x)*actualTubeAngleJet ell0 i x
    let DS n (x:X) := Real.cos (actualPhysicalTubeAngle (ell n) x)*actualTubeAngleJet (ell n) i x
    let DS0 (x:X) := Real.cos (actualPhysicalTubeAngle ell0 x)*actualTubeAngleJet ell0 i x
    (∀ x,Tendsto (fun n=>C n x) atTop (𝓝 (C0 x))) ∧
    (∀ x,Tendsto (fun n=>S n x) atTop (𝓝 (S0 x))) ∧
    (∀ x,Tendsto (fun n=>DC n x) atTop (𝓝 (DC0 x))) ∧
    (∀ x,Tendsto (fun n=>DS n x) atTop (𝓝 (DS0 x))) ∧
    (∃ K:ℝ,0≤K ∧ (∀ n x,|DC n x|≤K ∧ |DS n x|≤K) ∧ (∀ x,|DC0 x|≤K ∧ |DS0 x|≤K)) := by
  have h0 := ha.trans_le hLo0
  refine ⟨fun x=>(Real.continuous_cos.tendsto _).comp (actual_tube_angle_radius_limit ell ell0 h0 h x),
    fun x=>(tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_sin.tendsto _).comp (actual_tube_angle_radius_limit ell ell0 h0 h x)),
    fun x=>((Real.continuous_sin.tendsto _).comp (actual_tube_angle_radius_limit ell ell0 h0 h x)).mul (actual_tube_jet_radius_limit ell ell0 h0 h i x),
    fun x=>((Real.continuous_cos.tendsto _).comp (actual_tube_angle_radius_limit ell ell0 h0 h x)).mul (actual_tube_jet_radius_limit ell ell0 h0 h i x),?_⟩
  obtain ⟨C,hC,hB⟩ := actual_tube_angle_jet_uniform_bound (N:=N) (d:=d)
  have hb (e : ℝ) (he : a≤e) x : |actualTubeAngleJet e i x|≤C/a :=
    (hB e (ha.trans_le he) i x).trans (div_le_div_of_nonneg_left hC ha he)
  have hSin (e : ℝ) (he : a≤e) x : |Real.sin (actualPhysicalTubeAngle e x)*actualTubeAngleJet e i x|≤C/a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hb e he x)
  have hCos (e : ℝ) (he : a≤e) x : |Real.cos (actualPhysicalTubeAngle e x)*actualTubeAngleJet e i x|≤C/a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hb e he x)
  exact ⟨C/a,div_nonneg hC ha.le,fun n x=>⟨hSin (ell n) (hLo n) x,hCos (ell n) (hLo n) x⟩,fun x=>⟨hSin ell0 hLo0 x,hCos ell0 hLo0 x⟩⟩
#print axioms actual_tube_angle_radius_limit
#print axioms actual_tube_jet_radius_limit
#print axioms actual_tube_positive_radius_coeff_data
end LiebFiniteSpinSewing
