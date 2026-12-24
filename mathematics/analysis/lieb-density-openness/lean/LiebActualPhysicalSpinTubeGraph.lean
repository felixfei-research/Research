import LiebActualHilbertDirichletMultiplier

/-! The actual sine/cosine tube cut of the physical all-equal-spin projection.
The explicit smooth angle and its bounded Cartesian jets now imply the
actual retained and removed strong Dirichlet graphs, with no multiplier
or derivative realization hypothesis. -/
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

def actualPhysicalSpinRemoved (ell : ℝ) (v : X→V) (x : X) :=
  actualSpinTubeRemoved (actualPhysicalTubeAngle ell x) (v x)

def actualPhysicalSpinDeficit (ell : ℝ) (v : X→V) (x : X) :=
  (1-Real.sin (actualPhysicalTubeAngle ell x)) • actualSpinAllOneProjection (v x)

def actualPhysicalSpinRetained (ell : ℝ) (v : X→V) (x : X) :=
  v x-actualPhysicalSpinDeficit ell v x

def actualPhysicalSpinRemovedJet (ell : ℝ) (v : X→V) (w : I→X→V) (i : I) (x : X) :=
  Real.cos (actualPhysicalTubeAngle ell x) • actualSpinAllOneProjection (w i x)-
    (Real.sin (actualPhysicalTubeAngle ell x)*actualTubeAngleJet ell i x) • actualSpinAllOneProjection (v x)

def actualPhysicalSpinDeficitJet (ell : ℝ) (v : X→V) (w : I→X→V) (i : I) (x : X) :=
  (1-Real.sin (actualPhysicalTubeAngle ell x)) • actualSpinAllOneProjection (w i x)-
    (Real.cos (actualPhysicalTubeAngle ell x)*actualTubeAngleJet ell i x) • actualSpinAllOneProjection (v x)

def actualPhysicalSpinRetainedJet (ell : ℝ) (v : X→V) (w : I→X→V) (i : I) (x : X) :=
  w i x-actualPhysicalSpinDeficitJet ell v w i x

theorem actual_physical_spin_tube_graphs (Ω : Set X) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V) (h : ActualConfigSmoothDirichletGraph Ω v w)
    (ell : ℝ) (hℓ : 0<ell) :
    ActualConfigSmoothDirichletGraph Ω (actualPhysicalSpinRemoved ell v) (actualPhysicalSpinRemovedJet ell v w) ∧
      ActualConfigSmoothDirichletGraph Ω (actualPhysicalSpinDeficit ell v) (actualPhysicalSpinDeficitJet ell v w) ∧
      ActualConfigSmoothDirichletGraph Ω (actualPhysicalSpinRetained ell v) (actualPhysicalSpinRetainedJet ell v w) := by
  let P : V→L[ℝ] V := actualSpinAllOneProjection
  have hP := actual_smooth_Dirichlet_map_CLM Ω v w P h
  let θ : X→ℝ := actualPhysicalTubeAngle ell
  let Dθ : I→X→ℝ := actualTubeAngleJet ell
  have hθ : Continuous θ := (actual_physical_tube_angle_smooth ell).continuous
  have hDθ i : Continuous (Dθ i) := actual_tube_angle_jet_continuous ell i
  obtain ⟨C,hC,hB⟩ := actual_tube_angle_jet_uniform_bound (N:=N) (d:=d)
  let k : X→ℝ := fun x=>Real.cos (θ x)
  let Dk : I→X→ℝ := fun i x=>-(Real.sin (θ x)*Dθ i x)
  have hk : Continuous k := Real.continuous_cos.comp hθ
  have hDk i : Continuous (Dk i) := ((Real.continuous_sin.comp hθ).mul (hDθ i)).neg
  have hkd i Y z t : HasDerivAt (fun a=>k (i.1.insertNth (i.2.insertNth a z) Y))
      (Dk i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
    simpa [k,Dk,θ,Dθ,neg_mul] using (actual_tube_angle_cartesian_jet ell i Y z t).cos
  have hbk x : ‖k x‖≤1 := by simpa [k,Real.norm_eq_abs] using Real.abs_cos_le_one (θ x)
  have hbDk i x : ‖Dk i x‖≤C/ell := by
    simp only [Dk,Real.norm_eq_abs,abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hB ell hℓ i x)
  have hG := actual_Hilbert_smooth_Dirichlet_multiplier Ω hΩ _ _ hP k Dk hk hDk hkd 1 (C/ell)
    (by norm_num) (div_nonneg hC hℓ.le) hbk hbDk
  have hRemoved : ActualConfigSmoothDirichletGraph Ω (actualPhysicalSpinRemoved ell v) (actualPhysicalSpinRemovedJet ell v w) := by
    change ActualConfigSmoothDirichletGraph Ω (fun x=>Real.cos (θ x) • P (v x)) (fun i x=>Real.cos (θ x) • P (w i x)-(Real.sin (θ x)*Dθ i x) • P (v x))
    simpa [k,Dk,sub_eq_add_neg,neg_smul] using hG
  let m : X→ℝ := fun x=>1-Real.sin (θ x)
  let Dm : I→X→ℝ := fun i x=>-(Real.cos (θ x)*Dθ i x)
  have hm : Continuous m := continuous_const.sub (Real.continuous_sin.comp hθ)
  have hDm i : Continuous (Dm i) := ((Real.continuous_cos.comp hθ).mul (hDθ i)).neg
  have hmd i Y z t : HasDerivAt (fun a=>m (i.1.insertNth (i.2.insertNth a z) Y))
      (Dm i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
    simpa [m,Dm,θ,Dθ] using ((actual_tube_angle_cartesian_jet ell i Y z t).sin.const_sub 1)
  have hbm x : ‖m x‖≤1 := by
    have h := actual_physical_tube_angle_range ell x
    have hs : 0≤Real.sin (θ x) := Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith only [h.2,Real.pi_pos])
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.sin_le_one _))]
    change 1-Real.sin (θ x)≤1
    linarith only [hs]
  have hbDm i x : ‖Dm i x‖≤C/ell := by
    simp only [Dm,Real.norm_eq_abs,abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB ell hℓ i x)
  have hD := actual_Hilbert_smooth_Dirichlet_multiplier Ω hΩ _ _ hP m Dm hm hDm hmd 1 (C/ell)
    (by norm_num) (div_nonneg hC hℓ.le) hbm hbDm
  have hDeficit : ActualConfigSmoothDirichletGraph Ω (actualPhysicalSpinDeficit ell v) (actualPhysicalSpinDeficitJet ell v w) := by
    change ActualConfigSmoothDirichletGraph Ω (fun x=>(1-Real.sin (θ x)) • P (v x)) (fun i x=>(1-Real.sin (θ x)) • P (w i x)-(Real.cos (θ x)*Dθ i x) • P (v x))
    simpa [m,Dm,sub_eq_add_neg,neg_smul] using hD
  have hn := actual_smooth_Dirichlet_map_CLM Ω _ _ (-ContinuousLinearMap.id ℝ V) hDeficit
  have hR := actual_smooth_Dirichlet_graph_add Ω _ _ _ _ h hn
  refine ⟨hRemoved,hDeficit,?_⟩
  change ActualConfigSmoothDirichletGraph Ω (fun x=>v x-actualPhysicalSpinDeficit ell v x) (fun i x=>w i x-actualPhysicalSpinDeficitJet ell v w i x)
  simpa [sub_eq_add_neg] using hR

theorem actual_physical_spin_tube_separation (ell : ℝ) (hℓ : 0<ell) (v : X→V) (x : X)
    (h : actualPhysicalConfigRadius x≤ell) :
    actualPhysicalSpinRetained ell v x (actualAllOneSpin N s)=0 :=
  actual_spin_tube_retained_allone_zero _ (actual_physical_tube_angle_zero ell hℓ x h) _

theorem actual_physical_spin_tube_partition (ell : ℝ) (v : X→V) (x : X) :
    ‖actualPhysicalSpinRetained ell v x‖^2+‖actualPhysicalSpinRemoved ell v x‖^2=‖v x‖^2 :=
  actual_spin_tube_exact_partition _ _

theorem actual_physical_spin_tube_zero_outside (ell : ℝ) (hℓ : 0<ell) (v : X→V) (w : I→X→V)
    (i : I) (x : X) (h : 2*ell<actualPhysicalConfigRadius x) :
    actualPhysicalSpinRemoved ell v x=0 ∧ actualPhysicalSpinDeficit ell v x=0 ∧
      actualPhysicalSpinRemovedJet ell v w i x=0 ∧ actualPhysicalSpinDeficitJet ell v w i x=0 := by
  have hθ := actual_physical_tube_angle_full ell hℓ x h.le
  have hDθ := actual_tube_angle_jet_zero_outside ell hℓ i x h
  simp [actualPhysicalSpinRemoved,actualSpinTubeRemoved,actualPhysicalSpinDeficit,
    actualPhysicalSpinRemovedJet,actualPhysicalSpinDeficitJet,hθ,hDθ]

#print axioms actual_physical_spin_tube_graphs
#print axioms actual_physical_spin_tube_separation
#print axioms actual_physical_spin_tube_partition
#print axioms actual_physical_spin_tube_zero_outside
end LiebFiniteSpinSewing
