import RobinDilationIntegrated

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

theorem smooth_energy_norm (K : Region dim) {u : Point dim → ℝ} (hu : ContDiff ℝ 1 u) :
    smoothEnergy K u = ENNReal.ofReal (∑ i : Fin dim, ‖partialMap K.carrier i (regionJet K u hu)‖^2) := by
  rw [smooth_energy_link K hu,ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _) ]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) ]

theorem graph_dilation_gap (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {R : ℝ} (hR : 0≤R) (hRadius : ∀ z∈K.carrier, ‖z-c‖≤R)
    {s : ℝ} (hs : 1/2≤s) (hs1 : s<1) (u : H1 K) :
    ‖massMap K.carrier u.val-dilationOp K hc (show 0<s from by linarith) hs1
      (massMap K.carrier u.val)‖^2 ≤
        R^2*2^dim*(1-s)^2*(∑ i : Fin dim, ‖partialMap K.carrier i u.val‖^2) := by
  have hs0 : 0<s := by linarith
  let T := dilationOp K hc hs0 hs1
  let S : Set (BulkGraph K.carrier) := {v | ‖massMap K.carrier v-T (massMap K.carrier v)‖^2≤
      R^2*2^dim*(1-s)^2*(∑ i : Fin dim, ‖partialMap K.carrier i v‖^2)}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s := (smoothCore K : Set (BulkGraph K.carrier))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  have H := smooth_dilation_L2gap K hc hR hRadius hf hs hs1
  rw [smooth_energy_norm K hf] at H
  let hfm := cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  let hfd := dilation_memLp K hc hs0 hs1 hfm
  let hd := hfm.sub hfd
  change (∫⁻ z, ENNReal.ofReal (((f-f ∘ dilation c s) z)^2) ∂BulkMeasure K.carrier) ≤ _ at H
  rw [←SharpSteklov.steklov_memLp_norm_lintegral hd,MemLp.toLp_sub] at H
  have hfin : ENNReal.ofReal (R^2*2^dim*(1-s)^2) *
      ENNReal.ofReal (∑ i : Fin dim, ‖partialMap K.carrier i (regionJet K f hf)‖^2) ≠ ⊤ := by finiteness
  have H' := ENNReal.toReal_mono hfin H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤R^2*2^dim*(1-s)^2),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at H'
  change ‖massMap K.carrier (regionJet K f hf)-T (massMap K.carrier (regionJet K f hf))‖^2 ≤ _
  rw [regionJet_mass]
  change ‖hfm.toLp f-dilationOpFun K hc hs0 hs1 (hfm.toLp f)‖^2 ≤ _
  rw [dilation_op_actual]
  exact H'

#print axioms graph_dilation_gap
end RobinFull
