import LiebActualConstructedPhysicalTubeResidual

/-! Exact localized pointwise tube costs for the actual spin cut. For
at least two particles the actual relative radius has zero set of
Lebesgue measure zero, from a true particle-coordinate hyperplane. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_physical_radius_measurable : Measurable (actualPhysicalConfigRadius : X→ℝ) := by
  have h : (actualPhysicalConfigRadius : X→ℝ)=(fun x=>Real.sqrt (actualPhysicalRadiusSq x)) := by
    funext x
    rw [actual_physical_radius_sq_eq,Real.sqrt_sq (actual_physical_radius_nonnegative x)]
  rw [h]
  exact Real.continuous_sqrt.measurable.comp actual_physical_radius_sq_smooth.continuous.measurable

theorem actual_physical_radius_zero_wall (x : X) (h : actualPhysicalConfigRadius x=0)
    (i j : Fin (N+1)) : actualParticleWall i j x=0 := by
  have hi : ‖actualPhysicalRelativeCLM i x‖=0 :=
    le_antisymm (h ▸ actual_relative_norm_le_radius i x) (norm_nonneg _)
  have hj : ‖actualPhysicalRelativeCLM j x‖=0 :=
    le_antisymm (h ▸ actual_relative_norm_le_radius j x) (norm_nonneg _)
  rw [norm_eq_zero,actual_physical_relative_CLM_apply,sub_eq_zero] at hi hj
  have hEq : (WithLp.toLp 2 (x i) : Position (d+1))=WithLp.toLp 2 (x j) := hi.trans hj.symm
  have hx : x i 0=x j 0 := congrArg (fun p : Position (d+1)=>p 0) hEq
  rw [actual_particle_wall_formula,sub_eq_zero]
  exact hx.symm

theorem actual_physical_radius_ae_nonzero (hN : 0<N) :
    ∀ᵐ x : X ∂volume,actualPhysicalConfigRadius x≠0 := by
  let j : Fin (N+1) := ⟨1,by omega⟩
  have hn : (0:Fin (N+1))≠j := by intro h; have hv := congrArg Fin.val h; simp [j] at hv
  filter_upwards [actual_particle_wall_ae_nonzero (d:=d) 0 j hn] with x hx
  exact fun h=>hx (actual_physical_radius_zero_wall x h 0 j)

theorem actual_spin_tube_localized_value_bound (ell : ℝ) (hℓ : 0<ell) (v : X→V) (x : X) :
    ‖actualPhysicalSpinRemoved ell v x‖≤tubeWeight actualPhysicalConfigRadius ell x*‖actualSpinAllOneProjection (v x)‖ ∧
      ‖actualPhysicalSpinDeficit ell v x‖≤tubeWeight actualPhysicalConfigRadius ell x*‖actualSpinAllOneProjection (v x)‖ := by
  by_cases h : actualPhysicalConfigRadius x≤2*ell
  · have hθ := actual_physical_tube_angle_range ell x
    have hb := actual_tube_cutoff_pointwise _ hθ.1 hθ.2 (actualSpinAllOneProjection (v x))
    have hB : ‖actualPhysicalSpinRemoved ell v x‖≤‖actualSpinAllOneProjection (v x)‖ := hb.2
    have hD : ‖actualPhysicalSpinDeficit ell v x‖≤‖actualSpinAllOneProjection (v x)‖ := hb.1.trans hb.2
    simpa [tubeWeight,h] using And.intro hB hD
  · have hz := actual_physical_spin_tube_zero_outside ell hℓ v (fun _ _=>0) (0,0) x (lt_of_not_ge h)
    simp [hz.1,hz.2.1,tubeWeight,h]

theorem actual_spin_tube_localized_jet_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (ell : ℝ) (_ : 0<ell) (v : X→V) (w : I→X→V) (i : I) (x : X),
      let D := tubeWeight actualPhysicalConfigRadius ell x*‖actualSpinAllOneProjection (w i x)‖
      let A := tubeWeight actualPhysicalConfigRadius ell x*‖actualSpinAllOneProjection (v x)‖
      ‖actualPhysicalSpinRemovedJet ell v w i x‖^2≤2*D^2+2*(C/ell)^2*A^2 ∧
      ‖actualPhysicalSpinDeficitJet ell v w i x‖^2≤2*D^2+2*(C/ell)^2*A^2 := by
  obtain ⟨C,hC,hB⟩ := actual_tube_angle_jet_uniform_bound (N:=N) (d:=d)
  refine ⟨C,hC,?_⟩
  intro ell hℓ v w i x
  by_cases h : actualPhysicalConfigRadius x≤2*ell
  · have hθ := actual_physical_tube_angle_range ell x
    have h0 := actual_tube_directional_energy (actualPhysicalTubeAngle ell x) (actualTubeAngleJet ell i x) (C/ell)
      hθ.1 hθ.2 (div_nonneg hC hℓ.le) (hB ell hℓ i x)
      (actualSpinAllOneProjection (v x)) (actualSpinAllOneProjection (w i x))
    simpa [tubeWeight,h,actualPhysicalSpinRemovedJet,actualPhysicalSpinDeficitJet] using h0
  · have hz := actual_physical_spin_tube_zero_outside ell hℓ v w i x (lt_of_not_ge h)
    simp [hz.2.2.1,hz.2.2.2,tubeWeight,h]

#print axioms actual_physical_radius_measurable
#print axioms actual_physical_radius_zero_wall
#print axioms actual_physical_radius_ae_nonzero
#print axioms actual_spin_tube_localized_value_bound
#print axioms actual_spin_tube_localized_jet_bound
end LiebFiniteSpinSewing
