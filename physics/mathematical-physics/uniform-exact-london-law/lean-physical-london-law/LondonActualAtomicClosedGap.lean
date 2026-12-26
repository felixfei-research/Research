import LondonActualAtomicH1Readout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 14000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonAtomicGroundMemLp (hDim:Module.finrank ℝ E=3):MemLp (londonHydrogenOrbital μ) 2 μ:=
  (memLp_two_iff_integrable_sq ((Real.continuous_exp.comp continuous_norm.neg).div_const _).aestronglyMeasurable).2 (actual_london_hydrogen_normalized_density μ hDim).1

def londonAtomicGroundL2 (hDim:Module.finrank ℝ E=3):Lp ℝ 2 μ:=
  (londonAtomicGroundMemLp μ hDim).toLp _

lemma london_atomic_ground_l2_norm (hDim:Module.finrank ℝ E=3):‖londonAtomicGroundL2 μ hDim‖=1:=by
  have H:=london_atomic_l2_norm_sq μ _ (londonAtomicGroundMemLp μ hDim)
  unfold londonAtomicGroundL2
  simp_rw [Real.norm_eq_abs,sq_abs] at H
  rw [(actual_london_hydrogen_normalized_density μ hDim).2.1] at H
  nlinarith only [H,norm_nonneg ((londonAtomicGroundMemLp μ hDim).toLp _)]

lemma london_atomic_l2_inner_real {f g:E→ℝ}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫x:E,f x*g x ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hp hq
  rw [hp,hq]
  simp [mul_comm]

lemma london_atomic_core_projection_readout (hDim:Module.finrank ℝ E=3)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    ‖(londonAtomicLiteralGraph μ f hf hS).1‖^2-
        ⟪(londonAtomicLiteralGraph μ f hf hS).1,londonAtomicGroundL2 μ hDim⟫_ℝ^2=
    (∫x:E,(f x)^2 ∂μ)-(∫x:E,f x*londonHydrogenRaw x ∂μ)^2/londonHydrogenMass μ:=by
  unfold londonAtomicLiteralGraph londonAtomicGroundL2
  dsimp
  rw [london_atomic_l2_norm_sq μ,london_atomic_l2_inner_real μ]
  simp_rw [Real.norm_eq_abs,sq_abs]
  have hm:=actual_london_hydrogen_mass_pos μ hDim
  have H:(∫x:E,f x*londonHydrogenOrbital μ x ∂μ)=(∫x:E,f x*londonHydrogenRaw x ∂μ)/Real.sqrt (londonHydrogenMass μ):=by
    unfold londonHydrogenOrbital
    simp_rw [←mul_div_assoc]
    rw [integral_div]
  rw [H,div_pow,Real.sq_sqrt hm.le]

/-- Nonsharp, strictly positive true atomic excitation gap on the
closed physical H¹ graph of all compact C¹ orbitals. The spatial
projection is the actual normalized hydrogen orbital. -/
theorem actual_london_closed_atomic_positive_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀u:LondonAtomicH1Graph μ,u∈londonAtomicClosedH1Set μ→
      γ*(‖u.1‖^2-⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ^2)≤londonAtomicGraphEnergy μ u:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_hydrogen_full_positive_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro u hu
  let S: Set (LondonAtomicH1Graph μ):=
    {u | γ*(‖u.1‖^2-⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ^2)≤londonAtomicGraphEnergy μ u}
  have hP:Continuous fun u:LondonAtomicH1Graph μ=>γ*(‖u.1‖^2-⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ^2):=
    continuous_const.mul ((continuous_fst.norm.pow 2).sub ((continuous_fst.inner continuous_const).pow 2))
  have hQ:Continuous (londonAtomicGraphEnergy μ):=((londonAtomicCovCLM μ).continuous.norm.pow 2).div_const 2
  have hClosed:IsClosed S:=isClosed_le hP hQ
  have hSub:londonAtomicCoreSet μ⊆S:=by
    intro p hp
    obtain ⟨f,hf,hS,rfl⟩:=hp
    obtain ⟨R,hR,hSupp⟩:=london_atomic_compact_radius f hS
    change γ*(‖(londonAtomicLiteralGraph μ f hf hS).1‖^2-⟪(londonAtomicLiteralGraph μ f hf hS).1,londonAtomicGroundL2 μ hDim⟫_ℝ^2)≤londonAtomicGraphEnergy μ _
    rw [london_atomic_literal_energy μ hDim b f hf hS,london_atomic_core_projection_readout μ hDim f hf hS]
    exact hGap f hf R hR hSupp
  exact closure_minimal hSub hClosed hu

/-- The physical graph form is exactly equivalent to the full H¹
mass and kinetic graph norm after adding the mass. This follows from
the actual bounded radial multiplier, not an assumed closed form. -/
theorem actual_london_atomic_graph_coercive (u:LondonAtomicH1Graph μ):
    (‖u.1‖^2+‖u.2‖^2)/4≤londonAtomicGraphEnergy μ u+‖u.1‖^2 ∧
    londonAtomicGraphEnergy μ u+‖u.1‖^2≤2*(‖u.1‖^2+‖u.2‖^2):=by
  rw [london_atomic_graph_energy_apply]
  let P:=londonAtomicRadialL2 μ u.1
  have hP:‖P‖≤‖u.1‖:=london_atomic_radial_norm_bound μ u.1
  have hUp:‖u.2+P‖≤‖u.2‖+‖u.1‖:=(norm_add_le _ _).trans (add_le_add_left hP _)
  have hLow:‖u.2‖≤‖u.2+P‖+‖u.1‖:=by
    have H:=norm_sub_le (u.2+P) P
    rw [add_sub_cancel_right] at H
    exact H.trans (add_le_add_left hP _)
  have hU:=pow_le_pow_left₀ (norm_nonneg _) hUp 2
  have hL:=pow_le_pow_left₀ (norm_nonneg _) hLow 2
  change (‖u.1‖^2+‖u.2‖^2)/4≤‖u.2+P‖^2/2+‖u.1‖^2 ∧ ‖u.2+P‖^2/2+‖u.1‖^2≤2*(‖u.1‖^2+‖u.2‖^2)
  constructor <;> nlinarith only [hU,hL,sq_nonneg (‖u.2‖-‖u.1‖),sq_nonneg (‖u.2+P‖-‖u.1‖),sq_nonneg ‖u.1‖,sq_nonneg ‖u.2‖]

#print axioms actual_london_closed_atomic_positive_gap
#print axioms actual_london_atomic_graph_coercive
end
end LondonLower
