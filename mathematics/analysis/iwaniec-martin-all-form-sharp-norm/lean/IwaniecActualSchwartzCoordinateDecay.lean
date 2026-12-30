import IwaniecActualSchwartzExterior
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace BigOperators NNReal
namespace IwaniecMartin
variable {d E : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "V" => EuclideanSpace ℝ d
local notation "S" => 𝓢(V,E)

theorem actual_coordinate_norm_le_euclidean (x : d→ℝ) : ‖x‖≤‖(WithLp.toLp 2 x:V)‖ := by
  rw [Pi.norm_def]
  exact_mod_cast Finset.sup_le (fun i _=>PiLp.nnnorm_apply_le (WithLp.toLp 2 x : V) i)

theorem actual_schwartz_coordinate_decay (f : S) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ x:d→ℝ,1≤‖x‖→‖actualCoordinateSchwartz f x‖≤C*‖x‖^(-(k:ℝ)) := by
  let C := SchwartzMap.seminorm ℂ k 0 f
  have hC : 0≤C := by positivity
  refine ⟨C,hC,?_⟩
  intro x hx
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ f k (WithLp.toLp 2 x:V)
  change ‖(WithLp.toLp 2 x:V)‖^k * ‖actualCoordinateSchwartz f x‖≤C at h
  have hle := actual_coordinate_norm_le_euclidean x
  have hc := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle k) (norm_nonneg (actualCoordinateSchwartz f x))).trans h
  have hp : 0<‖x‖^k := pow_pos (by linarith) _
  rw [Real.rpow_neg (norm_nonneg x),Real.rpow_natCast]
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using hc)

#print axioms IwaniecMartin.actual_coordinate_norm_le_euclidean
#print axioms IwaniecMartin.actual_schwartz_coordinate_decay
end IwaniecMartin
