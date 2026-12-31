import SteklovDilationGapIntegrated

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

private theorem steklov_gap_real {a x y z : ℝ} (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (H : ENNReal.ofReal x^2≤ENNReal.ofReal a*(ENNReal.ofReal y^2+ENNReal.ofReal z^2)) :
    x^2≤a*(y^2+z^2) := by
  have H' := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal hx,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hy,ENNReal.toReal_ofReal hz] at H'
  exact H'

theorem steklov_graph_dilation_gap (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {s : ℝ} (hs : 1/2≤s) (hs1 : s<1)
    (u : steklovH1 K) :
    ‖steklovMassMap K u.val-steklovDilationOp K hc (show 0<s from by linarith) hs1 (steklovMassMap K u.val)‖^2≤
      8*(1-s)^2*(‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2) := by
  have hs0 : 0<s:=by linarith
  let T:=steklovDilationOp K hc hs0 hs1
  let S : Set (SteklovGraph K):={v | ‖steklovMassMap K v-T (steklovMassMap K v)‖^2≤
    8*(1-s)^2*(‖steklovDxMap K v‖^2+‖steklovDyMap K v‖^2)}
  have hS : IsClosed S:=isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(steklovSmoothCore K:Set (SteklovGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have H:=steklov_smooth_dilation_L2gap K hc hf hs hs1
  rw [steklov_smooth_energy_link K hf] at H
  let hfm:=steklov_bulk_cont_memLp K hf.continuous
  let hfd:=steklov_dilation_memLp K hc hs0 hs1 hfm
  have hd:=hfm.sub hfd
  change (∫⁻ z,ENNReal.ofReal (((f-f ∘ steklovDilation c s) z)^2) ∂steklovInteriorVolume K)≤_ at H
  rw [←steklov_memLp_norm_lintegral hd,MemLp.toLp_sub] at H
  have H' := steklov_gap_real (by positivity : 0≤8*(1-s)^2) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) H
  change ‖hfm.toLp f-steklovDilationOpFun K hc hs0 hs1 (hfm.toLp f)‖^2≤_
  rw [steklov_dilation_op_actual]
  exact H'

#print axioms steklov_graph_dilation_gap
end SharpSteklov
