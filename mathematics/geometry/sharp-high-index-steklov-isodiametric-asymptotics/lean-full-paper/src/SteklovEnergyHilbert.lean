import SteklovPhysicalTraceCompact
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000
abbrev SteklovEnergyL2 (K : DiameterAlignedBody) := WithLp 2 (SteklovGradL2 K × SteklovTraceL2 K)
def steklovEnergyMap (K : DiameterAlignedBody) : SteklovGraph K→L[ℝ] SteklovEnergyL2 K :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((steklovGradMap K).prod (steklovTraceMap K))
def steklovH1Energy (K : DiameterAlignedBody) : steklovH1 K→L[ℝ] SteklovEnergyL2 K :=
  (steklovEnergyMap K).comp (steklovH1 K).subtypeL

theorem steklov_energy_norm_sq (K : DiameterAlignedBody) (u : SteklovGraph K) :
    ‖steklovEnergyMap K u‖^2=‖steklovDxMap K u‖^2+‖steklovDyMap K u‖^2+‖steklovTraceMap K u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (steklovDxMap K u),
    ←real_inner_self_eq_norm_sq (steklovDyMap K u),←real_inner_self_eq_norm_sq (steklovTraceMap K u)]
  rfl

theorem steklov_H1_energy_antilip (K : DiameterAlignedBody) :
    ∃ C : ℝ≥0,AntilipschitzWith C (steklovH1Energy K) := by
  obtain ⟨A,B,hA,hB,hT⟩:=steklov_H1_coercivity K
  let C : ℝ≥0 := (1+A+B).toNNReal
  have hC : (1:ℝ)≤C := by change 1≤((1+A+B).toNNReal:ℝ); rw [Real.coe_toNNReal _ (by positivity)];linarith
  have hBnd (u : steklovH1 K) : ‖u‖≤(C:ℝ)*‖steklovH1Energy K u‖ := by
    have ht:=hT u
    have hN:=steklov_graph_norm_identity K u.val
    have hP:=steklov_energy_norm_sq K u.val
    change ‖u‖^2=_ at hN
    change ‖steklovH1Energy K u‖^2=_ at hP
    have hh : ‖u‖^2 ≤ (C:ℝ)*‖steklovH1Energy K u‖^2 := by
      rw [hN,hP]
      change _≤((1+A+B).toNNReal:ℝ)*_
      rw [Real.coe_toNNReal _ (by positivity)]
      have H1:=mul_nonneg hA (sq_nonneg ‖steklovDxMap K u.val‖)
      have H2:=mul_nonneg hA (sq_nonneg ‖steklovDyMap K u.val‖)
      have H3:=mul_nonneg hB (sq_nonneg ‖steklovTraceMap K u.val‖)
      nlinarith only [ht,H1,H2,H3]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply hh.trans
    gcongr
    nlinarith
  refine ⟨C,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact hBnd (u-v)

theorem steklov_H1_energy_closed (K : DiameterAlignedBody) : IsClosed (range (steklovH1Energy K)) := by
  obtain ⟨C,hC⟩:=steklov_H1_energy_antilip K
  exact hC.isClosed_range (steklovH1Energy K).uniformContinuous

theorem steklov_H1_energy_injective (K : DiameterAlignedBody) : Function.Injective (steklovH1Energy K) := by
  obtain ⟨C,hC⟩:=steklov_H1_energy_antilip K
  exact hC.injective

def steklovEnergySpace (K : DiameterAlignedBody) : Submodule ℝ (SteklovEnergyL2 K) :=
  LinearMap.range ((steklovH1Energy K).toLinearMap)
instance (K : DiameterAlignedBody) : CompleteSpace (steklovEnergySpace K) :=
  by
    change CompleteSpace (range (steklovH1Energy K))
    exact (steklov_H1_energy_closed K).completeSpace_coe

def steklovEnergyEquiv (K : DiameterAlignedBody) : steklovH1 K ≃L[ℝ] steklovEnergySpace K :=
  by
    let F := (steklovH1Energy K).codRestrict (steklovEnergySpace K) (fun u=>⟨u,rfl⟩)
    exact ContinuousLinearEquiv.ofBijective F
      (LinearMap.ker_eq_bot.mpr (fun u v h=>steklov_H1_energy_injective K (congrArg Subtype.val h)))
      (LinearMap.range_eq_top.mpr (fun y=>by obtain ⟨u,hu⟩:=y.property;exact ⟨u,Subtype.ext hu⟩))

#print axioms steklov_energy_norm_sq
#print axioms steklov_H1_energy_closed
#print axioms steklovEnergyEquiv
end SharpSteklov
