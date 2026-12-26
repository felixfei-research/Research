import ScottActualFreeKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1200000

def componentWeight (I:Finset (Fin d))(k:Space d):ℝ:=4*Real.pi^2*(∑ i∈I,(k i)^2)
theorem component_weight_nonnegative (I:Finset (Fin d))(k:Space d):0≤componentWeight I k:=by
  unfold componentWeight;positivity

theorem component_weight_measurable (I:Finset (Fin d)):Measurable (componentWeight I):=by
  unfold componentWeight
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>(PiLp.continuous_apply 2 _ i).measurable.pow_const 2))

theorem component_weight_full (k:Space d):componentWeight Finset.univ k=kineticWeight k:=by
  unfold componentWeight kineticWeight
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,sq_abs]

theorem component_weight_le (I:Finset (Fin d))(k:Space d):componentWeight I k≤kineticWeight k:=by
  rw [←component_weight_full]
  unfold componentWeight
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _=>sq_nonneg (k i))) (by positivity)

def componentKinetic (I:Finset (Fin d)):L→ₗ.[ℂ] L:=
  kineticPullback actualFourierUnitary (actualMultiplier volume (componentWeight I))

theorem component_kinetic_selfadjoint (I:Finset (Fin d)):
    IsSelfAdjoint (componentKinetic (H:=H) I):=by
  exact kinetic_pullback_selfadjoint (actualFourierUnitary (H:=H) (d:=d)) _
    (actual_multiplier_selfadjoint (H:=H) volume (componentWeight I) (component_weight_nonnegative I)
      (component_weight_measurable I)) (multiplier_nonnegative (H:=H) volume _ (component_weight_nonnegative I))

theorem actual_component_domain (I:Finset (Fin d))(u:(actualFreeKinetic (H:=H) (d:=d)).domain):
    (u:L)∈(componentKinetic I).domain:=by
  let f:=actualFourierUnitary (u:L)
  have hw:MemLp (fun k=>kineticWeight k • f k) 2 volume:=u.prop
  change MemLp (fun k=>componentWeight I k • f k) 2 volume
  apply hw.norm.mono' ((component_weight_measurable I).aestronglyMeasurable.smul (Lp.memLp f).1)
  filter_upwards [] with k
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (component_weight_nonnegative I k),
    Real.norm_of_nonneg (kinetic_weight_nonnegative k)]
  exact mul_le_mul_of_nonneg_right (component_weight_le I k) (norm_nonneg _)

def componentOnFull (I:Finset (Fin d))(u:(actualFreeKinetic (H:=H) (d:=d)).domain):L :=
  componentKinetic I ⟨(u:L),actual_component_domain I u⟩

theorem component_on_full_fourier (I:Finset (Fin d))(u:(actualFreeKinetic (H:=H) (d:=d)).domain):
    actualFourierUnitary (componentOnFull I u)=ᵐ[volume]
      (fun k=>componentWeight I k • actualFourierUnitary (u:L) k):=by
  have hm:MemLp (fun k=>componentWeight I k • actualFourierUnitary (u:L) k) 2 volume:=actual_component_domain I u
  change actualFourierUnitary (actualFourierUnitary.symm (hm.toLp _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hm.coeFn_toLp

theorem component_energy_le (I:Finset (Fin d))(u:(actualFreeKinetic (H:=H) (d:=d)).domain):
    0≤(⟪(u:L),componentOnFull I u⟫_ℂ).re ∧
    (⟪(u:L),componentOnFull I u⟫_ℂ).re≤(⟪(u:L),actualFreeKinetic u⟫_ℂ).re:=by
  let U:=actualFourierUnitary (H:=H) (d:=d)
  let f:=U (u:L)
  let c:=U (componentOnFull I u)
  let w:=U (actualFreeKinetic u)
  rw [←U.inner_map_map (x:=(u:L)),←U.inner_map_map (x:=(u:L)) (y:=actualFreeKinetic u)]
  change 0≤(⟪f,c⟫_ℂ).re ∧ (⟪f,c⟫_ℂ).re≤(⟪f,w⟫_ℂ).re
  rw [L2.inner_def,L2.inner_def]
  change 0≤Complex.reCLM (∫ k:Space d,⟪f k,c k⟫_ℂ) ∧
    Complex.reCLM (∫ k:Space d,⟪f k,c k⟫_ℂ)≤Complex.reCLM (∫ k:Space d,⟪f k,w k⟫_ℂ)
  rw [←Complex.reCLM.integral_comp_comm (L2.integrable_inner f c),
    ←Complex.reCLM.integral_comp_comm (L2.integrable_inner f w)]
  have hc:=component_on_full_fourier I u
  have hw:=actual_free_kinetic_fourier_graph u
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hc] with k hk
    change 0≤(⟪f k,c k⟫_ℂ).re
    change c k=componentWeight I k • f k at hk
    rw [hk]
    change 0≤(⟪f k,(componentWeight I k:ℂ) • f k⟫_ℂ).re
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (component_weight_nonnegative I k) (inner_self_nonneg (𝕜:=ℂ))
  · apply integral_mono_ae (Complex.reCLM.integrable_comp (L2.integrable_inner f c))
      (Complex.reCLM.integrable_comp (L2.integrable_inner f w))
    filter_upwards [hc,hw] with k hk hl
    change (⟪f k,c k⟫_ℂ).re≤(⟪f k,w k⟫_ℂ).re
    change c k=componentWeight I k • f k at hk
    change w k=kineticWeight k • f k at hl
    rw [hk,hl]
    change (⟪f k,(componentWeight I k:ℂ) • f k⟫_ℂ).re≤(⟪f k,(kineticWeight k:ℂ) • f k⟫_ℂ).re
    simp only [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right (component_weight_le I k) (inner_self_nonneg (𝕜:=ℂ))

end
end ScottKinetic
#print axioms ScottKinetic.component_kinetic_selfadjoint
#print axioms ScottKinetic.actual_component_domain
#print axioms ScottKinetic.component_energy_le
