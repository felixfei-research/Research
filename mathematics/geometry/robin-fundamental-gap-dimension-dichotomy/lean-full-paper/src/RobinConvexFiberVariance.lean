import RobinConvexFiberMean
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1000000
theorem convex_fiber_width_pos (K : Region 2) (x : ℝ) (hN : (convexOpenFiber K x).Nonempty) :
    sInf (convexOpenFiber K x)<sSup (convexOpenFiber K x) := by
  rw [convex_open_fiber_eq K x] at hN
  exact nonempty_Ioo.mp hN
theorem convex_fiber_one_mass (K : Region 2) (x : ℝ) (hN : (convexOpenFiber K x).Nonempty) :
    0<∫ y in convexOpenFiber K x,(1:ℝ)^2 := by
  have H:=convex_fiber_width_pos K x hN
  rw [convex_open_fiber_eq K x]
  simp [integral_const,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr H.le),sub_pos.mpr H]
theorem convex_fiber_remainder_at (K : Region 2) (x : ℝ) {f : Point 2→ℝ}
    (hf : MemLp (fun y=>f (planeCart x y)) 2 (volume.restrict (convexOpenFiber K x))) :
    MemLp (fun y=>convexFiberRemainder K f (planeCart x y)) 2 (volume.restrict (convexOpenFiber K x)) ∧
    (∫ y in convexOpenFiber K x,(convexFiberRemainder K f (planeCart x y))^2)≤
      ∫ y in convexOpenFiber K x,(f (planeCart x y))^2 := by
  let S:=convexOpenFiber K x
  have hFin : IsFiniteMeasure (volume.restrict S) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono subset_closure).trans_lt (convex_open_fiber_bounded K x).isCompact_closure.measure_lt_top
  letI := hFin
  have hMem : MemLp (fun _ : ℝ=>convexFiberMean K f x) 2 (volume.restrict S):=memLp_const _
  constructor
  · exact hf.sub hMem
  · by_cases hN : S.Nonempty
    · have hG : MemLp (fun _ : ℝ=>(1:ℝ)) 2 (volume.restrict S):=memLp_const _
      have H:=real_l2_remainder_contract hf hG (convex_fiber_one_mass K x hN)
      simp only [mul_one,one_pow] at H
      simpa [convexFiberRemainder,convexFiberMean,convex_fiber_integral] using H
    · have hE : S=∅:=Set.not_nonempty_iff_eq_empty.mp hN
      change ∫ y in S,_≤∫ y in S,_
      simp [hE]
#print axioms convex_fiber_width_pos
#print axioms convex_fiber_one_mass
#print axioms convex_fiber_remainder_at
end RobinFull
