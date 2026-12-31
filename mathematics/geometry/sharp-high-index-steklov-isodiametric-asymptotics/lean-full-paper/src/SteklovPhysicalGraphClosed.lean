import SteklovLocalWeakMollification

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

def steklovH1Physical (K : DiameterAlignedBody) : steklovH1 K →L[ℝ] SteklovPhysicalL2 K :=
  (steklovPhysicalMap K).comp (steklovH1 K).subtypeL

theorem steklov_physical_norm_sq (K : DiameterAlignedBody) (u : SteklovGraph K) :
    ‖steklovPhysicalMap K u‖^2=
      ‖steklovMassMap K u‖^2+‖steklovDxMap K u‖^2+‖steklovDyMap K u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (steklovMassMap K u),
    ←real_inner_self_eq_norm_sq (steklovDxMap K u),←real_inner_self_eq_norm_sq (steklovDyMap K u)]
  change ⟪steklovMassMap K u,steklovMassMap K u⟫_ℝ+
    (⟪steklovDxMap K u,steklovDxMap K u⟫_ℝ+⟪steklovDyMap K u,steklovDyMap K u⟫_ℝ)=_
  ring

theorem steklov_H1_physical_antilip (K : DiameterAlignedBody) :
    ∃ C : ℝ≥0,AntilipschitzWith C (steklovH1Physical K) := by
  obtain ⟨A,B,hA,hB,hT⟩ := steklov_H1_trace_estimate K
  let C : ℝ≥0 := (1+2*A+B/2).toNNReal
  have hC : (1:ℝ)≤C := by change 1≤((1+2*A+B/2).toNNReal:ℝ); rw [Real.coe_toNNReal _ (by positivity)];linarith
  have hBnd (u : steklovH1 K) : ‖u‖≤(C:ℝ)*‖steklovH1Physical K u‖ := by
    have ht:=hT u (1/2) (by norm_num) le_rfl
    have hN:=steklov_graph_norm_identity K u.val
    have hP:=steklov_physical_norm_sq K u.val
    change ‖u‖^2=_ at hN
    change ‖steklovH1Physical K u‖^2=_ at hP
    have hh : ‖u‖^2 ≤ (C:ℝ)*‖steklovH1Physical K u‖^2 := by
      rw [hN,hP]
      change _≤((1+2*A+B/2).toNNReal:ℝ)*_
      rw [Real.coe_toNNReal _ (by positivity)]
      have H1:=mul_nonneg (show 0≤2*A by positivity) (sq_nonneg ‖steklovDxMap K u.val‖)
      have H2:=mul_nonneg (show 0≤2*A by positivity) (sq_nonneg ‖steklovDyMap K u.val‖)
      have H3:=mul_nonneg (show 0≤B/2 by positivity) (sq_nonneg ‖steklovMassMap K u.val‖)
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

theorem steklov_H1_physical_closed (K : DiameterAlignedBody) :
    IsClosed (range (steklovH1Physical K)) := by
  obtain ⟨C,hC⟩:=steklov_H1_physical_antilip K
  exact hC.isClosed_range (steklovH1Physical K).uniformContinuous

theorem steklov_H1_physical_injective (K : DiameterAlignedBody) :
    Function.Injective (steklovH1Physical K) := by
  obtain ⟨C,hC⟩:=steklov_H1_physical_antilip K
  exact hC.injective

#print axioms steklov_H1_physical_closed
#print axioms steklov_H1_physical_injective
end SharpSteklov
