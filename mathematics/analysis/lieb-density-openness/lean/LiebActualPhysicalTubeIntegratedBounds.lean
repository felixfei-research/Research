import LiebActualPhysicalTubeEnergyPointwise

/-! Actual integration of the localized pointwise tube costs. All terms
are genuine L² state / Cartesian jet fields in the physical spin fibre.
The only missing small-scale input is the relative-ball Poincare bound
for the localized projected mass; no derivative realization is assumed. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

def actualPhysicalTubeCost (ell : ℝ) (f : X→V) : ℝ :=
  ∫ x,(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2

theorem actual_physical_tube_weight_measurable (ell : ℝ) :
    Measurable (tubeWeight (actualPhysicalConfigRadius : X→ℝ) ell) :=
  measurable_const.ite (measurableSet_le actual_physical_radius_measurable measurable_const) measurable_const

theorem actual_physical_tube_weight_bound (ell : ℝ) (x : X) :
    0≤tubeWeight actualPhysicalConfigRadius ell x ∧ tubeWeight actualPhysicalConfigRadius ell x≤1 := by
  unfold tubeWeight
  split_ifs <;> norm_num

theorem actual_physical_tube_cost_integrable (ell : ℝ) (f : X→V) (hf : MemLp f 2) :
    Integrable (fun x=>(tubeWeight actualPhysicalConfigRadius ell x*‖f x‖)^2) := by
  have hF := actual_Hilbert_multiplier_memLp (tubeWeight actualPhysicalConfigRadius ell) f
    (actual_physical_tube_weight_measurable ell).aestronglyMeasurable hf 1 (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (actual_physical_tube_weight_bound ell x).1]
      exact (actual_physical_tube_weight_bound ell x).2)
  have hI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using hI

theorem actual_physical_tube_value_integral_bound (Ω : Set X) (hΩ : IsOpen Ω)
    (v : X→V) (w : I→X→V) (h : ActualConfigSmoothDirichletGraph Ω v w) (ell : ℝ) (hℓ : 0<ell) :
    let M := actualPhysicalTubeCost ell (fun x=>actualSpinAllOneProjection (v x))
    (∫ x,‖actualPhysicalSpinRemoved ell v x‖^2)≤M ∧
      (∫ x,‖actualPhysicalSpinDeficit ell v x‖^2)≤M := by
  have hv := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr h)).1
  have hm := actual_physical_tube_cost_integrable ell _ (hv.continuousLinearMap_comp actualSpinAllOneProjection)
  have hG := actual_physical_spin_tube_graphs Ω hΩ v w h ell hℓ
  have hB := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hG.1)).1
  have hC := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hG.2.1)).1
  have hBI := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hCI := (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  constructor
  · exact integral_mono hBI hm (fun x=>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (actual_physical_tube_weight_bound ell x).1 (norm_nonneg _))).mpr
        (actual_spin_tube_localized_value_bound ell hℓ v x).1)
  · exact integral_mono hCI hm (fun x=>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (actual_physical_tube_weight_bound ell x).1 (norm_nonneg _))).mpr
        (actual_spin_tube_localized_value_bound ell hℓ v x).2)

theorem actual_physical_tube_jet_integral_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (Ω : Set X) (hΩ : IsOpen Ω) (v : X→V) (w : I→X→V)
      (h : ActualConfigSmoothDirichletGraph Ω v w) (ell : ℝ) (_ : 0<ell) (i : I),
      let M := actualPhysicalTubeCost ell (fun x=>actualSpinAllOneProjection (v x))
      let D := actualPhysicalTubeCost ell (fun x=>actualSpinAllOneProjection (w i x))
      (∫ x,‖actualPhysicalSpinRemovedJet ell v w i x‖^2)≤2*D+2*(C/ell)^2*M ∧
      (∫ x,‖actualPhysicalSpinDeficitJet ell v w i x‖^2)≤2*D+2*(C/ell)^2*M := by
  obtain ⟨C,hC,hD⟩ := actual_spin_tube_localized_jet_bound (N:=N) (d:=d) (s:=s) (K:=K)
  refine ⟨C,hC,?_⟩
  intro Ω hΩ v w h ell hℓ i
  have hvw := actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr h)
  have hm := actual_physical_tube_cost_integrable ell _ (hvw.1.continuousLinearMap_comp actualSpinAllOneProjection)
  have hI := actual_physical_tube_cost_integrable ell _ ((hvw.2 i).continuousLinearMap_comp actualSpinAllOneProjection)
  have hG := actual_physical_spin_tube_graphs Ω hΩ v w h ell hℓ
  have hB := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hG.1)).2 i
  have hC' := (actual_config_Dirichlet_graph_memLp _ _ _
    ((actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mpr hG.2.1)).2 i
  have hBI := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hCI := (memLp_two_iff_integrable_sq_norm hC'.aestronglyMeasurable).mp hC'
  dsimp only
  unfold actualPhysicalTubeCost
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hI.const_mul 2) (hm.const_mul _)]
  constructor
  · exact integral_mono hBI ((hI.const_mul 2).add (hm.const_mul _)) (fun x=>(hD ell hℓ v w i x).1)
  · exact integral_mono hCI ((hI.const_mul 2).add (hm.const_mul _)) (fun x=>(hD ell hℓ v w i x).2)

#print axioms actual_physical_tube_weight_measurable
#print axioms actual_physical_tube_weight_bound
#print axioms actual_physical_tube_cost_integrable
#print axioms actual_physical_tube_value_integral_bound
#print axioms actual_physical_tube_jet_integral_bound
end LiebFiniteSpinSewing
