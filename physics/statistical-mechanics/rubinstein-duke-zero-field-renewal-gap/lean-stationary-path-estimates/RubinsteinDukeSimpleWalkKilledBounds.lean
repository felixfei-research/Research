import RubinsteinDukeSimpleWalkSineKill
namespace RubinsteinDuke

def rdSignSurvive (W:ℕ)(x:ℤ):List Bool→Prop
 | []=>0<x ∧ x<(W:ℤ)
 | a::as=>0<x ∧ x<(W:ℤ) ∧ rdSignSurvive W (x+rdSign a) as

noncomputable instance (W:ℕ)(x:ℤ)(as:List Bool):Decidable (rdSignSurvive W x as):=Classical.propDecidable _

theorem rd_sign_killed_iter_word (W k:ℕ)(F:ℤ→ℝ)(x:ℤ):
    rdSignKilledIter W k F x=rdSignWordExpectation k
      (fun as=>if rdSignSurvive W x as then F (x+rdSignWordTotal as) else 0):=by
  induction k generalizing x with
  | zero=>simp [rdSignKilledIter,rdSignWordExpectation,rdSignSurvive,rdSignWordTotal]
  | succ k ih=>
    simp only [rdSignKilledIter,rdSignKilledStep,rdSignWordExpectation,rdSignSurvive,rdSignWordTotal,
      rdSign,Bool.false_eq_true,if_false,if_true]
    by_cases h:0<x ∧ x<(W:ℤ)
    · rw [if_pos h,ih,ih]
      simp only [h.1,h.2,true_and]
      simp only [sub_eq_add_neg,add_assoc]
    · rw [if_neg h]
      have h1:∀ as:List Bool,¬(0<x ∧ x<↑W ∧ rdSignSurvive W (x+-1) as):=by
        intro as hh;exact h ⟨hh.1,hh.2.1⟩
      have h2:∀ as:List Bool,¬(0<x ∧ x<↑W ∧ rdSignSurvive W (x+1) as):=by
        intro as hh;exact h ⟨hh.1,hh.2.1⟩
      simp only [h1,h2,if_false,rd_sign_word_constant]
      norm_num

theorem rd_sign_survive_endpoint {W:ℕ}{x:ℤ}{as:List Bool}(h:rdSignSurvive W x as):
    0<x+rdSignWordTotal as ∧ x+rdSignWordTotal as<(W:ℤ):=by
  induction as generalizing x with
  | nil=>simpa [rdSignSurvive,rdSignWordTotal] using h
  | cons a as ih=>
    have H:=ih h.2.2
    simpa [rdSignWordTotal,add_assoc] using H

theorem rd_sign_survive_pad {W:ℕ}{x:ℤ}{as:List Bool}(h:rdSignSurvive W x as)(q:ℕ):
    rdSignSurvive (W+2*q) (x+(q:ℤ)) as:=by
  induction as generalizing x with
  | nil=>
    simp only [rdSignSurvive,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h ⊢
    constructor <;> omega
  | cons a as ih=>
    simp only [rdSignSurvive] at h ⊢
    refine ⟨by omega,by push_cast;omega,?_⟩
    rw [show x+(q:ℤ)+rdSign a=(x+rdSign a)+(q:ℤ) by ring]
    exact ih h.2.2

theorem rd_sign_padded_sine_endpoint_lower (W q:ℕ)(hq:0<q)(x:ℤ)(hx0:0<x)(hxW:x<(W:ℤ)):
    Real.sin (Real.pi*(q:ℝ)/((W+2*q:ℕ):ℝ))≤rdSignSine (W+2*q) (x+(q:ℤ)):=by
  have hW:0<W+2*q:=by omega
  have hW':0<((W+2*q:ℕ):ℝ):=by exact_mod_cast hW
  have hq':0<(q:ℝ):=by exact_mod_cast hq
  have hx0':0<(x:ℝ):=by exact_mod_cast hx0
  have hxW':(x:ℝ)<(W:ℝ):=by exact_mod_cast hxW
  have h0:0<x+(q:ℤ):=by omega
  have h1:x+(q:ℤ)<((W+2*q:ℕ):ℤ):=by push_cast;omega
  rw [rd_sign_sine_on_closed _ hW _ h0.le h1.le]
  push_cast
  let a:=Real.pi*(q:ℝ)/((W:ℝ)+2*(q:ℝ))
  let z:=Real.pi*((x:ℝ)+(q:ℝ))/((W:ℝ)+2*(q:ℝ))
  have hden:0<(W:ℝ)+2*(q:ℝ):=by positivity
  have ha0:0≤a:=by dsimp [a];positivity
  have ha1:a≤Real.pi/2:=by
    dsimp [a];apply (div_le_iff₀ hden).mpr
    nlinarith [show 0≤(W:ℝ) by positivity,Real.pi_pos]
  have haz:a≤z:=by dsimp [a,z];apply div_le_div_of_nonneg_right _ hden.le;nlinarith [Real.pi_pos]
  have hza:z≤Real.pi-a:=by
    dsimp [a,z]
    rw [le_sub_iff_add_le,←add_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hxW'.le Real.pi_pos.le]
  change Real.sin a≤Real.sin z
  by_cases hz:z≤Real.pi/2
  · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos],ha1⟩ ⟨by linarith, hz⟩ haz
  · rw [←Real.sin_pi_sub z]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos],ha1⟩
      ⟨by linarith [Real.pi_pos],by linarith⟩ (by linarith)

theorem rd_sign_killed_survival_padded_upper (W q k:ℕ)(hq:0<q)(x:ℤ):
    Real.sin (Real.pi*(q:ℝ)/((W+2*q:ℕ):ℝ))*rdSignKilledIter W k (fun _=>1) x≤
      (Real.cos (Real.pi/((W+2*q:ℕ):ℝ)))^k*rdSignSine (W+2*q) (x+(q:ℤ)):=by
  have hW:0<W+2*q:=by omega
  rw [←rd_sign_sine_killed_iter _ hW]
  rw [rd_sign_killed_iter_word,rd_sign_killed_iter_word,←rd_sign_word_smul]
  apply rd_sign_word_mono
  intro as _
  by_cases h:rdSignSurvive W x as
  · rw [if_pos h,if_pos (rd_sign_survive_pad h q),mul_one]
    have he:=rd_sign_survive_endpoint h
    rw [show x+(q:ℤ)+rdSignWordTotal as=(x+rdSignWordTotal as)+(q:ℤ) by ring]
    exact rd_sign_padded_sine_endpoint_lower W q hq _ he.1 he.2
  · rw [if_neg h,mul_zero]
    split
    · exact (rd_sign_sine_bounds _ hW _).1
    · exact le_rfl

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_sign_killed_iter_word
#print axioms RubinsteinDuke.rd_sign_killed_survival_padded_upper
