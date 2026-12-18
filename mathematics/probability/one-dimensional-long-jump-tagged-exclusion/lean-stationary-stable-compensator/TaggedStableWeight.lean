import TaggedStableKernel
open Set MeasureTheory Filter
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo

theorem power_jump_bound {α θ A q : ℝ} (hA : 0<A) (hq1 : 1≤q) (hq2 : q≤2) (n : ℕ) :
    ‖powerJump α θ A n‖ ≤ (varianceEnvelope θ/A^q) * ((n:ℝ)+1)^(q-1-α) := by
  have hm : 0<(n:ℝ)+1 := by positivity
  unfold powerJump
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hm _)]
  refine (div_le_div_of_nonneg_right (wave_norm_between θ _ q (div_pos hm hA) hq1 hq2)
    (Real.rpow_nonneg hm.le _)).trans_eq ?_
  rw [Real.div_rpow hm.le hA.le,show q-1-α=q-(1+α) by ring,Real.rpow_sub hm]
  ring

theorem translated_rpow_summable {p : ℝ} (hp : 1<p) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^(-p)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  apply h.congr
  intro n
  rw [Real.rpow_neg (show 0≤(n:ℝ)+1 by positivity),Nat.cast_add,Nat.cast_one]

theorem stable_jump_norm_summable {α θ A : ℝ} (hα : 1<α) (hA : 0<A) :
    Summable (fun n => ‖powerJump α θ A n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((translated_rpow_summable hα).mul_left
      (varianceEnvelope θ/A^(1:ℝ)))
  intro n
  simpa only [sub_self,zero_sub] using power_jump_bound (α:=α) (θ:=θ) hA (q:=1) le_rfl (by norm_num) n

noncomputable def fluctuationExponent (α : ℝ) : ℝ := (α+2)/2

theorem stable_jump_sq_bound {α θ A : ℝ} (hα1 : 3/2≤α) (hα2 : α<2) (hA : 0<A) :
    let q := fluctuationExponent α
    Summable (fun n => ‖powerJump α θ A n‖^2) ∧
    (∑' n,‖powerJump α θ A n‖^2) ≤
      (varianceEnvelope θ/A^q)^2*(∑' n : ℕ,((n:ℝ)+1)^(2*(q-1-α))) := by
  dsimp only
  let q := fluctuationExponent α
  have hq1 : 1≤q := by dsimp [q,fluctuationExponent]; linarith
  have hq2 : q≤2 := by dsimp [q,fluctuationExponent]; linarith
  have hp : 1< -(2*(q-1-α)) := by dsimp [q,fluctuationExponent]; linarith
  have hs : Summable (fun n : ℕ => ((n:ℝ)+1)^(2*(q-1-α))) := by
    simpa only [neg_neg] using translated_rpow_summable hp
  have hdom (n : ℕ) : ‖powerJump α θ A n‖^2≤
      (varianceEnvelope θ/A^q)^2*((n:ℝ)+1)^(2*(q-1-α)) := by
    have hm : 0<(n:ℝ)+1 := by positivity
    have h := pow_le_pow_left₀ (norm_nonneg _) (power_jump_bound (α:=α) (θ:=θ) hA hq1 hq2 n) 2
    rw [mul_pow,←Real.rpow_two (((n:ℝ)+1)^(q-1-α)),
      ←Real.rpow_mul hm.le,mul_comm (q-1-α) (2:ℝ)] at h
    exact h
  have hs' := hs.mul_left ((varianceEnvelope θ/A^q)^2)
  have h := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖powerJump α θ A n‖) hdom hs'
  exact ⟨h,by rw [←tsum_mul_left]; exact h.tsum_le_tsum hdom hs'⟩
end TaggedStable
