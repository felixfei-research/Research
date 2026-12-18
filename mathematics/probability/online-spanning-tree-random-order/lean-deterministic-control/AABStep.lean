import AABMeshState
import AABGrid
import AABLocalCost
open Set Finset MeasureTheory
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

theorem stepControl_cellAverage {K : ℕ} {v : ℕ → Rates K} {dt : ℝ} (hdt : 0 < dt)
    (j : ℕ) : cellAverage dt (stepControl dt v) j = v j := by
  let a := meshTime dt j
  let b := meshTime dt (j+1)
  have hd : b-a = dt := by dsimp [a,b]; rw [meshTime_succ]; ring
  have hab : a ≤ b := by linarith
  have ha (t : ℝ) (ht : t ∈ Ioo a b) : stepControl dt v t = v j := by
    apply stepControl_open_cell hdt
    simpa [a,b,meshTime,Nat.cast_add] using ht
  funext i
  change (∫ t in a..b, stepControl dt v t i)/(b-a) = _
  have he : ∫ t in a..b, stepControl dt v t i = ∫ _ in a..b, v j i := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => congrFun (ha t ht) i
  rw [he, intervalIntegral.integral_const,smul_eq_mul,hd]
  field_simp

set_option maxHeartbeats 400000 in
theorem local_step_cost_lower {K : ℕ} {h M dt : ℝ} {v : ℕ → Rates K} {z : ℝ → State K}
    (hv : ∀ j, v j ∈ Icc 0 (fun _=>M)) (hz : Solution h (stepControl dt v) z)
    (L B C : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => running p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hC : ∀ p ∈ block K M, |running p.1 p.2| ≤ C)
    (hdt : 0 < dt) (j : ℕ) (hj : meshTime dt (j+1) ≤ h) :
    (∫ t in meshTime dt j..meshTime dt (j+1), running (z t) (stepControl dt v t)) ≤
      dt*running (z (meshTime dt j)) (v j) + (L:ℝ)*B*dt^2 := by
  let a := meshTime dt j
  let b := meshTime dt (j+1)
  have hd : b-a = dt := by dsimp [a,b]; rw [meshTime_succ]; ring
  have hab : a ≤ b := by linarith
  have ha : 0 ≤ a := by dsimp [a,meshTime]; positivity
  change (∫ t in a..b, running (z t) (stepControl dt v t)) ≤
      dt*running (z a) (v j) + (L:ℝ)*B*dt^2
  have he : ∫ t in a..b, running (z a) (stepControl dt v t) =
    ∫ _ in a..b, running (z a) (v j) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hv' := stepControl_open_cell (v:=v) hdt
      (by simpa [a,b,meshTime,Nat.cast_add] using ht : t ∈ Ioo ((j:ℝ)*dt) (((j:ℝ)+1)*dt))
    simp only [hv']
  have hl := local_cost_reverse_freeze (stepControl_admissible hv) hz L B C hL hB hC
    a b ha (by linarith) hj
  rwa [he,intervalIntegral.integral_const,smul_eq_mul,hd] at hl

theorem sum_cells_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (dt : ℝ) (N : ℕ) (hi : ∀ j < N,
      IntervalIntegrable f volume (meshTime dt j) (meshTime dt (j+1))) :
    (∑ j ∈ Finset.range N, ∫ t in meshTime dt j..meshTime dt (j+1), f t) =
      ∫ t in 0..meshTime dt N, f t := by
  have hz : meshTime dt 0=0 := by simp [meshTime]
  have h_int (j : ℕ) (hj : j ≤ N) : IntervalIntegrable f volume 0 (meshTime dt j) := by
    induction j with
    | zero => simp [hz]
    | succ j ih => exact (ih (by omega)).trans (hi j (by omega))
  induction N with
  | zero => simp [hz]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hi j (by omega)) (fun j hj => h_int j (by omega)),
      intervalIntegral.integral_add_adjacent_intervals (h_int N (by omega)) (hi N (by omega))]

#print axioms stepControl_cellAverage
#print axioms local_step_cost_lower
#print axioms sum_cells_integral
end OnlineTreeControl
