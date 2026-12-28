import RubinsteinDukeSimpleWalkCharacteristic
open Finset
namespace RubinsteinDuke

noncomputable def rdSignKilledStep (W:ℕ)(F:ℤ→ℝ)(x:ℤ):ℝ:=
  if 0<x ∧ x<(W:ℤ) then (F (x-1)+F (x+1))/2 else 0

noncomputable def rdSignKilledIter (W:ℕ):ℕ→(ℤ→ℝ)→ℤ→ℝ
 | 0,F=>fun x=>if 0<x ∧ x<(W:ℤ) then F x else 0
 | k+1,F=>rdSignKilledStep W (rdSignKilledIter W k F)

noncomputable def rdSignSine (W:ℕ)(x:ℤ):ℝ:=
  if 0<x ∧ x<(W:ℤ) then Real.sin (Real.pi*(x:ℝ)/(W:ℝ)) else 0

theorem rd_sign_sine_bounds (W:ℕ)(hW:0<W)(x:ℤ):0≤rdSignSine W x ∧ rdSignSine W x≤1:=by
  unfold rdSignSine
  split
  · rename_i h
    have hW':0<(W:ℝ):=by exact_mod_cast hW
    have hx0:0<(x:ℝ):=by exact_mod_cast h.1
    have hxW:(x:ℝ)<(W:ℝ):=by exact_mod_cast h.2
    have hangle:Real.pi*(x:ℝ)/(W:ℝ)<Real.pi:=(div_lt_iff₀ hW').mpr
      (by nlinarith [mul_lt_mul_of_pos_left hxW Real.pi_pos])
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by positivity) hangle).le,Real.sin_le_one _⟩
  · norm_num

theorem rd_sign_sine_on_closed (W:ℕ)(hW:0<W)(x:ℤ)(hx0:0≤x)(hxW:x≤(W:ℤ)):
    rdSignSine W x=Real.sin (Real.pi*(x:ℝ)/(W:ℝ)):=by
  by_cases h:0<x ∧ x<(W:ℤ)
  · simp [rdSignSine,h]
  · rw [rdSignSine,if_neg h]
    have H:x=0 ∨ x=(W:ℤ):=by omega
    rcases H with h|h
    · simp [h]
    · have hw:(W:ℝ)≠0:=by exact_mod_cast hW.ne'
      rw [h,Int.cast_natCast,mul_div_cancel_right₀ _ hw,Real.sin_pi]

theorem rd_sign_sine_exact_eigen (W:ℕ)(hW:0<W)(x:ℤ):
    rdSignKilledStep W (rdSignSine W) x=Real.cos (Real.pi/(W:ℝ))*rdSignSine W x:=by
  unfold rdSignKilledStep
  by_cases h:0<x ∧ x<(W:ℤ)
  · rw [if_pos h,rd_sign_sine_on_closed W hW (x-1) (by omega) (by omega),
      rd_sign_sine_on_closed W hW (x+1) (by omega) (by omega),rd_sign_sine_on_closed W hW x (by omega) (by omega)]
    rw [show Real.pi*((x-1:ℤ):ℝ)/(W:ℝ)=Real.pi*(x:ℝ)/(W:ℝ)-Real.pi/(W:ℝ) by push_cast;ring,
      show Real.pi*((x+1:ℤ):ℝ)/(W:ℝ)=Real.pi*(x:ℝ)/(W:ℝ)+Real.pi/(W:ℝ) by push_cast;ring,
      Real.sin_sub,Real.sin_add]
    ring
  · simp [rdSignSine,h]

theorem rd_sign_killed_iter_smul (W k:ℕ)(c:ℝ)(F:ℤ→ℝ)(x:ℤ):
    rdSignKilledIter W k (fun y=>c*F y) x=c*rdSignKilledIter W k F x:=by
  induction k generalizing x with
  | zero=>simp [rdSignKilledIter]
  | succ k ih=>simp only [rdSignKilledIter,rdSignKilledStep,ih];split <;> ring

theorem rd_sign_sine_killed_iter (W:ℕ)(hW:0<W)(k:ℕ)(x:ℤ):
    rdSignKilledIter W k (rdSignSine W) x=(Real.cos (Real.pi/(W:ℝ)))^k*rdSignSine W x:=by
  induction k generalizing x with
  | zero=>simp only [rdSignKilledIter,pow_zero,one_mul];split <;> rename_i h <;> simp [rdSignSine,h]
  | succ k ih=>
    have HH:(rdSignKilledIter W k (rdSignSine W))=(fun y=>(Real.cos (Real.pi/(W:ℝ)))^k*rdSignSine W y):=funext ih
    simp only [rdSignKilledIter,HH,rdSignKilledStep]
    have H:=rd_sign_sine_exact_eigen W hW x
    unfold rdSignKilledStep at H
    by_cases hx:0<x ∧ x<(W:ℤ)
    · rw [if_pos hx] at H ⊢
      rw [pow_succ,mul_assoc,←H]
      ring
    · rw [if_neg hx]
      simp [rdSignSine,hx]

theorem rd_sign_killed_iter_mono (W k:ℕ)(F G:ℤ→ℝ)(h:∀ x,F x≤G x)(x:ℤ):
    rdSignKilledIter W k F x≤rdSignKilledIter W k G x:=by
  induction k generalizing x with
  | zero=>simp only [rdSignKilledIter];split <;> simp [h]
  | succ k ih=>
    simp only [rdSignKilledIter,rdSignKilledStep]
    split
    · exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
    · exact le_rfl

theorem rd_sign_killed_survival_lower (W:ℕ)(hW:0<W)(k:ℕ)(x:ℤ):
    (Real.cos (Real.pi/(W:ℝ)))^k*rdSignSine W x≤rdSignKilledIter W k (fun _=>1) x:=by
  rw [←rd_sign_sine_killed_iter W hW]
  exact rd_sign_killed_iter_mono W k _ _ (fun y=>(rd_sign_sine_bounds W hW y).2) x

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_sign_sine_exact_eigen
#print axioms RubinsteinDuke.rd_sign_sine_killed_iter
#print axioms RubinsteinDuke.rd_sign_killed_survival_lower
