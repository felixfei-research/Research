import LyonsProjectiveBorel
noncomputable section
namespace LyonsTransport
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
variable {d : ℕ}
local notation "State" => SignatureState d

def projectiveDistance (R : ℕ) (q t : State) : ℝ :=
    ∑' n, projLevel (fun w : Fin n→Fin d => q.val (List.ofFn w)-t.val (List.ofFn w)) *
      ((R+1:ℕ):ℝ)^n

theorem entire_difference (q t : State) : entireWords (fun w => q.val w-t.val w) := by
  intro R hR
  have hq := (entireProjective_iff _).mp q.property.1 R hR
  have ht := (entireProjective_iff _).mp t.property.1 R hR
  apply (hq.add ht).of_nonneg_of_le (fun _ => by positivity)
  intro n
  rw [← add_mul,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ => norm_sub_le _ _) (by positivity)

theorem weightedWords_dist_degree (R : ℕ) (q t : State) :
    dist (weightedWords R q) (weightedWords R t) =
      ∑' n, (∑ w : Fin n→Fin d, ‖q.val (List.ofFn w)-t.val (List.ofFn w)‖)*((R+1:ℕ):ℝ)^n := by
  rw [weightedWords_dist_eq]
  have hs := summable_word_majorant _ (entire_difference q t) ((R+1:ℕ):ℝ) (by positivity)
  have H := (hs.hasSum.tsum_fiberwise List.length).tsum_eq
  rw [← H]
  apply tsum_congr
  intro n
  change (∑' w : {w : List (Fin d) // w.length=n},
    ‖q.val w.val-t.val w.val‖ * ((R+1:ℕ):ℝ)^w.val.length) = _
  rw [degree_word_fibers (fun w => ‖q.val w-t.val w‖ * ((R+1:ℕ):ℝ)^w.length) n]
  simp [Finset.sum_mul]

theorem projective_and_word_metrics_cofinal (R : ℕ) (q t : State) :
    projectiveDistance R q t ≤ dist (weightedWords R q) (weightedWords R t) ∧
      dist (weightedWords R q) (weightedWords R t) ≤ projectiveDistance (d*(R+1)) q t := by
  rw [weightedWords_dist_degree]
  let p := fun n => projLevel (fun w : Fin n→Fin d => q.val (List.ofFn w)-t.val (List.ofFn w))
  let e := entire_difference q t
  have hP (R : ℕ) : Summable fun n => p n * ((R+1:ℕ):ℝ)^n :=
    (entireWords_iff_projective _).mp e _ (by positivity)
  have hW := e ((R+1:ℕ):ℝ) (by positivity)
  have C (n : ℕ) := projective_coord_comparison (fun w : Fin n→Fin d => q.val (List.ofFn w)-t.val (List.ofFn w))
  constructor
  · exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (C n).2.1 (by positivity))
      (hP R) hW
  · apply Summable.tsum_le_tsum _ hW (hP (d*(R+1)))
    intro n
    apply (mul_le_mul_of_nonneg_right (C n).2.2 (by positivity)).trans
    rw [mul_comm ((d:ℝ)^n * _),← mul_assoc,mul_comm (((R+1:ℕ):ℝ)^n),← mul_pow]
    rw [mul_comm (p n)]
    unfold p
    apply mul_le_mul_of_nonneg_right _ (C n).1
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith

#print axioms projective_and_word_metrics_cofinal

theorem projective_tendsto_iff {α : Type*} {F : Filter α} (v : α→State) (q : State) :
    Tendsto v F (@nhds State (projectiveWordTopology d) q) ↔
      ∀ R : ℕ, Tendsto (fun i => projectiveDistance R (v i) q) F (𝓝 0) := by
  unfold projectiveWordTopology
  rw [nhds_induced, tendsto_comap_iff,tendsto_pi_nhds]
  simp only [Function.comp_def]
  constructor
  · intro T R
    exact squeeze_zero' (Eventually.of_forall fun i => tsum_nonneg (fun n =>
      mul_nonneg (projective_coord_comparison _).1 (by positivity)))
      (Eventually.of_forall fun i => (projective_and_word_metrics_cofinal R (v i) q).1)
      (tendsto_iff_dist_tendsto_zero.mp (T R))
  · intro T R
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun i => (projective_and_word_metrics_cofinal R (v i) q).2)
      (T (d*(R+1))))

#print axioms projective_tendsto_iff
end LyonsTransport
