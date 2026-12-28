import RubinsteinDukeSimpleWalkGridTransfer
namespace RubinsteinDuke

def rdWalkWordHit (η D x:ℝ):List Bool→Prop
 | []=>η < |x|
 | a::as=>η < |x| ∨ rdWalkWordHit η D (x+(rdSign a:ℝ)/D) as

noncomputable instance (η D x:ℝ)(as:List Bool):Decidable (rdWalkWordHit η D x as):=Classical.propDecidable _

theorem rd_walk_shifted_fourth_ge (D x:ℝ)(k:ℕ):
    x^4≤rdSignWordExpectation k (fun as=>(x+(rdSignWordTotal as:ℝ)/D)^4):=by
  have HE:(fun as:List Bool=>(x+(rdSignWordTotal as:ℝ)/D)^4)=
    (fun as=>x^4+(4*x^3/D)*(rdSignWordTotal as:ℝ)+(6*x^2/D^2)*(rdSignWordTotal as:ℝ)^2+
      (4*x/D^3)*(rdSignWordTotal as:ℝ)^3+(D^4)⁻¹*(rdSignWordTotal as:ℝ)^4):=by
    funext as;ring
  rw [HE]
  simp only [rd_sign_word_add,rd_sign_word_smul,rd_sign_word_constant,rd_sign_word_first,rd_sign_word_second,
    rd_sign_word_third,rd_sign_word_fourth]
  have H4:0≤3*(k:ℝ)^2-2*(k:ℝ):=by
    rw [←rd_sign_word_fourth]
    have H:=rd_sign_word_mono k (fun _=>0) (fun as=>(rdSignWordTotal as:ℝ)^4) (fun as _=>by positivity)
    simpa [rd_sign_word_constant] using H
  have H2:0≤(6*x^2/D^2)*(k:ℝ):=by positivity
  have H4':0≤(D^4)⁻¹*(3*(k:ℝ)^2-2*(k:ℝ)):=mul_nonneg (by positivity) H4
  linarith

theorem rd_walk_word_maximal_fourth (η D:ℝ)(hη:0<η)(k:ℕ)(x:ℝ):
    η^4*rdSignWordExpectation k (fun as=>if rdWalkWordHit η D x as then 1 else 0)≤
      rdSignWordExpectation k (fun as=>(x+(rdSignWordTotal as:ℝ)/D)^4):=by
  have Habs (y:ℝ):η < |y| →η^4≤y^4:=by
    intro hy
    have HH:=pow_le_pow_left₀ hη.le hy.le 4
    rw [←abs_pow,abs_of_nonneg (by positivity)] at HH
    exact HH
  induction k generalizing x with
  | zero=>
    simp only [rdSignWordExpectation,rdWalkWordHit,rdSignWordTotal,Int.cast_zero,zero_div,add_zero]
    split
    · simpa using Habs x ‹_›
    · rw [mul_zero];positivity
  | succ k ih=>
    by_cases h:η < |x|
    · have HH:rdSignWordExpectation (k+1) (fun as=>if rdWalkWordHit η D x as then (1:ℝ) else 0)=1:=by
        calc
          _=rdSignWordExpectation (k+1) (fun _=>(1:ℝ)):=by
            apply rd_sign_word_congr_support
            intro as ha
            cases as with
            | nil=>simp at ha
            | cons a as=>simp [rdWalkWordHit,h]
          _=1:=rd_sign_word_constant _ _
      rw [HH,mul_one]
      exact (Habs x h).trans (rd_walk_shifted_fourth_ge D x (k+1))
    · simp only [rdSignWordExpectation,rdWalkWordHit,h,false_or,rdSignWordTotal,Int.cast_add,add_div]
      have HH1:=ih (x+(rdSign false:ℝ)/D)
      have HH2:=ih (x+(rdSign true:ℝ)/D)
      rw [mul_add,←mul_div_assoc,←mul_div_assoc]
      simp only [add_assoc] at HH1 HH2
      linarith [HH1,HH2]

theorem rd_walk_zero_maximal_bound (η D:ℝ)(hη:0<η)(hD:0<D)(k:ℕ):
    rdSignWordExpectation k (fun as=>if rdWalkWordHit η D 0 as then 1 else 0)≤
      3*(k:ℝ)^2/(η^4*D^4):=by
  have H:=rd_walk_word_maximal_fourth η D hη k 0
  simp only [zero_add,div_pow] at H
  rw [show (fun as:List Bool=>(rdSignWordTotal as:ℝ)^4/D^4)=(fun as=>(D^4)⁻¹*(rdSignWordTotal as:ℝ)^4) by funext as;ring,
    rd_sign_word_smul,rd_sign_word_fourth] at H
  apply (le_div_iff₀ (mul_pos (pow_pos hη 4) (pow_pos hD 4))).mpr
  have H1:=mul_le_mul_of_nonneg_right H (pow_nonneg hD.le 4)
  have HE:(D^4)⁻¹*(3*(k:ℝ)^2-2*(k:ℝ))*D^4=3*(k:ℝ)^2-2*(k:ℝ):=by field_simp
  rw [HE] at H1
  nlinarith only [H1,show 0≤(k:ℝ) by positivity]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_word_maximal_fourth
#print axioms RubinsteinDuke.rd_walk_zero_maximal_bound
