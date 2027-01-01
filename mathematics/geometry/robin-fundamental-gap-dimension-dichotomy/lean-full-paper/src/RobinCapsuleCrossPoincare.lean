import RobinCapsuleCrossChart
import RobinUnitBallField
import RobinThinBulkReadout
import RobinConstantH1
import RobinAlignedEndpointH1
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2200000
def capCrossMean (d:ℕ) (ε:ℝ) (f:Ambient d→ℝ) (x:ℝ):ℝ:=(∫ y in ball (0:CrossSection d) 1,f (capCrossPull d ε (x,y)))/omegaCross d
theorem cap_cross_volume_pos (d:ℕ):0<omegaCross d:=by
  unfold omegaCross Measure.real
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0,mem_ball_self zero_lt_one⟩).ne' (measure_ball_lt_top.ne)
theorem cap_cross_poincare (d:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ (ε x:ℝ) (f:Ambient d→ℝ),ContDiff ℝ 1 f→
      (∫ y in ball (0:CrossSection d) 1,(f (capCrossPull d ε (x,y))-capCrossMean d ε f x)^2)≤
      C*ε^2*(∑ i:Fin (d+1),∫ y in ball (0:CrossSection d) 1,(bulkPartial i.succ f (capCrossPull d ε (x,y)))^2) := by
  let K:Region (d+1):=(capUnitBall d).region
  obtain ⟨C,hC,hP⟩:=uniform_convex_mean_zero_poincare K (c:=0) (r:=1) (R:=1) zero_lt_one zero_le_one (fun z hz=>by
    change z∈ball 0 1 at hz
    simpa [mem_ball,dist_zero_right] using (show dist z 0≤1 from le_of_lt hz))
  refine ⟨C,hC,?_⟩
  intro ε x f hf
  let g:=fun y:CrossSection d=>f (capCrossPull d ε (x,y))
  let m:=capCrossMean d ε f x
  have hg:ContDiff ℝ 1 g:=cap_cross_chart_smooth d ε x hf
  let w:=fun y:CrossSection d=>g y-m
  have hw:ContDiff ℝ 1 w:=hg.sub contDiff_const
  let u:=H1SmoothValue K w hw
  have hmean:⟪constantBulk K,H1Mass K u⟫_ℝ=0:=by
    unfold constantBulk
    rw [fixed_memLp_inner]
    have H:(∫ z,(1:ℝ)*H1Mass K u z ∂BulkMeasure K.carrier)=∫ z,w z ∂BulkMeasure K.carrier:=by
      apply integral_congr_ae
      filter_upwards [H1_smooth_mass_ae K w hw] with z hz
      change (1:ℝ)*H1Mass K u z=w z
      rw [hz,one_mul]
    rw [H]
    have hI:Integrable g (BulkMeasure K.carrier):=(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hg.continuous).integrable (by norm_num)
    unfold w
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    have hμ:(BulkMeasure K.carrier).real univ=omegaCross d:=by simp [BulkMeasure,K,capUnitBall,ballRegion,omegaCross,Measure.real]
    rw [hμ]
    change (∫ z in ball (0:CrossSection d) 1,g z)-omegaCross d*((∫ z in ball (0:CrossSection d) 1,g z)/omegaCross d)=0
    field_simp [(cap_cross_volume_pos d).ne']
    ring
  have H:=hP K (by rfl) (by rfl) u hmean
  rw [show u=H1SmoothValue K w hw from rfl,smooth_H1_mass_norm_sq] at H
  have hp (i:Fin (d+1)):bulkPartial i w=fun y=>ε*bulkPartial i.succ f (capCrossPull d ε (x,y)):=by
    funext y
    have E:=((hg.differentiable (by simp) y).hasFDerivAt.sub_const m).fderiv
    change fderiv ℝ w y=fderiv ℝ g y at E
    unfold bulkPartial
    rw [E]
    exact cap_cross_chart_partial d ε x hf y i
  simp_rw [smooth_H1_partial_norm_sq,hp,mul_pow,integral_const_mul,←Finset.mul_sum] at H
  unfold w g at H
  change _≤C*(ε^2*_) at H
  rw [←mul_assoc] at H
  exact H
#print axioms cap_cross_volume_pos
#print axioms cap_cross_poincare
end RobinFull
