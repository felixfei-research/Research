import SteklovMollifyContinuous
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_graph_mollify_gap (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1) (hε : 0<ε)
    (hMargin : ∀ z∈K.carrier,closedBall (steklovDilation c s z) ε⊆interior K.carrier)
    (u : steklovH1 K) :
    ‖steklovDilationOp K hc (show 0<s from by linarith) hs1 (steklovMassMap K u.val)-
      steklovDilationOp K hc (show 0<s from by linarith) hs1 (steklovMollOp K ε hε (steklovMassMap K u.val))‖^2≤
      8*ε^2*(‖steklovDxMap K u.val‖^2+‖steklovDyMap K u.val‖^2) := by
  have hs0 : 0<s:=by linarith
  let T:=steklovDilationOp K hc hs0 hs1
  let S : Set (SteklovGraph K):={v | ‖T (steklovMassMap K v)-T (steklovMollOp K ε hε (steklovMassMap K v))‖^2≤
    8*ε^2*(‖steklovDxMap K v‖^2+‖steklovDyMap K v‖^2)}
  have hS : IsClosed S:=isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(steklovSmoothCore K:Set (SteklovGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have H:=steklov_smooth_mollify_uniform_gap K c hs hs1 hε hMargin hf
  rw [steklov_smooth_energy_link K hf] at H
  let hfm:=steklov_bulk_cont_memLp K hf.continuous
  let g:=steklovMollify ε hε ((interior K.carrier).indicator f)
  let hgm:=steklov_bulk_cont_memLp K (steklov_mollify_smooth ε hε _ (steklov_indicator_memLp K hfm)).continuous
  let hfd:=steklov_dilation_memLp K hc hs0 hs1 hfm
  let hgd:=steklov_dilation_memLp K hc hs0 hs1 hgm
  have hd:=hfd.sub hgd
  change (∫⁻ z,ENNReal.ofReal (((f ∘ steklovDilation c s-g ∘ steklovDilation c s) z)^2) ∂steklovInteriorVolume K)≤_ at H
  rw [←steklov_memLp_norm_lintegral hd,MemLp.toLp_sub] at H
  have H' := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤8*ε^2),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at H'
  change ‖T (hfm.toLp f)-T (steklovMollOp K ε hε (hfm.toLp f))‖^2≤_
  rw [steklov_mollOp_actual]
  change ‖steklovDilationOpFun K hc hs0 hs1 (hfm.toLp f)-steklovDilationOpFun K hc hs0 hs1 (hgm.toLp g)‖^2≤_
  rw [steklov_dilation_op_actual,steklov_dilation_op_actual]
  exact H'
#print axioms steklov_graph_mollify_gap
end SharpSteklov
