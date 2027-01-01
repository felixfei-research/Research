import RobinMollifyContinuous
import RobinLocalMollifyUniformGap
import RobinGraphDilationGap

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000

theorem graph_mollify_gap (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1) (hε : 0<ε)
    (hMargin : ∀ z∈closure K.carrier,closedBall (dilation c s z) ε⊆K.carrier)
    (u : H1 K) :
    ‖dilationOp K hc (show 0<s from by linarith) hs1 (massMap K.carrier u.val)-
      dilationOp K hc (show 0<s from by linarith) hs1 (robinMollOp K ε hε (massMap K.carrier u.val))‖^2 ≤
      2^dim*ε^2*(∑ i : Fin dim, ‖partialMap K.carrier i u.val‖^2) := by
  have hs0 : 0<s := by linarith
  let T := dilationOp K hc hs0 hs1
  let S : Set (BulkGraph K.carrier) := {v | ‖T (massMap K.carrier v)-T (robinMollOp K ε hε (massMap K.carrier v))‖^2 ≤
      2^dim*ε^2*(∑ i : Fin dim, ‖partialMap K.carrier i v‖^2)}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s := (smoothCore K : Set (BulkGraph K.carrier))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have H := robin_smooth_mollify_uniform_gap K c hs hs1 hε hMargin hf
  rw [smooth_energy_norm K hf] at H
  let hfm := cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  let g := robinMollify dim ε hε (K.carrier.indicator f)
  let hgm := cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet
    (robin_mollify_smooth dim ε hε _ (robin_indicator_memLp K hfm)).continuous
  let hfd := dilation_memLp K hc hs0 hs1 hfm
  let hgd := dilation_memLp K hc hs0 hs1 hgm
  let hd := hfd.sub hgd
  change (∫⁻ z,ENNReal.ofReal (((f ∘ dilation c s-g ∘ dilation c s) z)^2) ∂BulkMeasure K.carrier)≤_ at H
  rw [←SharpSteklov.steklov_memLp_norm_lintegral hd,MemLp.toLp_sub] at H
  have hfin : ENNReal.ofReal (2^dim*ε^2) * ENNReal.ofReal
      (∑ i : Fin dim, ‖partialMap K.carrier i (regionJet K f hf)‖^2) ≠ ⊤ := by finiteness
  have H' := ENNReal.toReal_mono hfin H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤(2:ℝ)^dim*ε^2),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at H'
  change ‖T (massMap K.carrier (regionJet K f hf))-T (robinMollOp K ε hε (massMap K.carrier (regionJet K f hf)))‖^2≤_
  rw [regionJet_mass]
  change ‖T (hfm.toLp f)-T (robinMollOp K ε hε (hfm.toLp f))‖^2≤_
  rw [robin_mollOp_actual]
  change ‖dilationOpFun K hc hs0 hs1 (hfm.toLp f)-dilationOpFun K hc hs0 hs1 (hgm.toLp g)‖^2≤_
  rw [dilation_op_actual,dilation_op_actual]
  exact H'

#print axioms graph_mollify_gap
end RobinFull
