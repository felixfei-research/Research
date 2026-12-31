import GarrigueOriginalBasisExistence
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal
open MeasureTheory Set FermionicCompactness
namespace GarrigueFull
theorem physical_L2_has_nonempty_basis (N d:ℕ) :
    ∃ s:Set (Lp ℂ 2 (volume:Measure (PhysicalConfig d N))),∃ b:HilbertBasis s ℂ (Lp ℂ 2 (volume:Measure (PhysicalConfig d N))),Countable s ∧ Nonempty s := by
  let Y:=PhysicalConfig d N
  let L:=Lp ℂ 2 (volume:Measure Y)
  let S:Set Y:=Metric.ball 0 1
  have hS:MeasurableSet S:=Metric.isOpen_ball.measurableSet
  have hf:(volume:Measure Y) S≠⊤:=measure_ball_lt_top.ne
  have hp:0<(volume:Measure Y) S:=Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self (by norm_num)⟩
  let x:L:=indicatorConstLp 2 hS hf (1:ℂ)
  have hn:0<‖x‖:=by
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    simp only [norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _
  obtain ⟨s,b,hc⟩:=physical_euclidean_L2_countableBasis N d
  exact ⟨s,b,hc,basis_nonempty_of_nonzero b x (norm_pos_iff.mp hn)⟩
#print axioms physical_L2_has_nonempty_basis
end GarrigueFull
