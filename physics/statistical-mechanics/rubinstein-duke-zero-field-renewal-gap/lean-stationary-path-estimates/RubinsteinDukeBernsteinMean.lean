import RubinsteinDukeStationaryGridRefinement
open Finset
namespace RubinsteinDuke

/-- Finite independent Bernoulli count expectation. This is a scalar
finite combinatorial operator, not an assumed Gaussian measure. -/
noncomputable def rdBernoulliCountExpectation (p:ℝ):ℕ→(ℕ→ℝ)→ℝ
 | 0,F=>F 0
 | k+1,F=>(1-p)*rdBernoulliCountExpectation p k F+
    p*rdBernoulliCountExpectation p k (fun j=>F (j+1))

theorem rd_bernoulli_count_constant (p c:ℝ)(k:ℕ):
    rdBernoulliCountExpectation p k (fun _=>c)=c:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [rdBernoulliCountExpectation,ih];ring

theorem rd_bernoulli_count_add (p:ℝ)(k:ℕ)(F G:ℕ→ℝ):
    rdBernoulliCountExpectation p k (fun j=>F j+G j)=
      rdBernoulliCountExpectation p k F+rdBernoulliCountExpectation p k G:=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>simp only [rdBernoulliCountExpectation,ih];ring

theorem rd_bernoulli_count_smul (p c:ℝ)(k:ℕ)(F:ℕ→ℝ):
    rdBernoulliCountExpectation p k (fun j=>c*F j)=c*rdBernoulliCountExpectation p k F:=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>simp only [rdBernoulliCountExpectation,ih];ring

theorem rd_bernoulli_count_mono_support (p:ℝ)(hp:0≤p)(hp1:p≤1)(k:ℕ)(F G:ℕ→ℝ)
    (h:∀ j,j≤k → F j≤G j):
    rdBernoulliCountExpectation p k F≤rdBernoulliCountExpectation p k G:=by
  induction k generalizing F G with
  | zero=>exact h 0 (by omega)
  | succ k ih=>
    simp only [rdBernoulliCountExpectation]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih F G (fun j hj=>h j (by omega))) (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left (ih (fun j=>F (j+1)) (fun j=>G (j+1)) (fun j hj=>h (j+1) (by omega))) hp)

theorem rd_bernoulli_count_first (p:ℝ)(k:ℕ):
    rdBernoulliCountExpectation p k (fun j=>(j:ℝ))=(k:ℝ)*p:=by
  induction k with
  | zero=>simp [rdBernoulliCountExpectation]
  | succ k ih=>
    simp only [rdBernoulliCountExpectation,ih,Nat.cast_add,Nat.cast_one]
    rw [rd_bernoulli_count_add,ih,rd_bernoulli_count_constant]
    ring

theorem rd_bernoulli_count_second (p:ℝ)(k:ℕ):
    rdBernoulliCountExpectation p k (fun j=>(j:ℝ)^2)=(k:ℝ)*p*(1-p)+((k:ℝ)*p)^2:=by
  induction k with
  | zero=>simp [rdBernoulliCountExpectation]
  | succ k ih=>
    simp only [rdBernoulliCountExpectation,ih,Nat.cast_add,Nat.cast_one]
    have H:(fun j:ℕ=>((j:ℝ)+1)^2)=(fun j:ℕ=>(j:ℝ)^2+2*(j:ℝ)+1):=by funext j;ring
    rw [H,rd_bernoulli_count_add,rd_bernoulli_count_add,rd_bernoulli_count_smul,
      rd_bernoulli_count_first,ih,rd_bernoulli_count_constant]
    ring

theorem rd_bernoulli_normalized_variance (p:ℝ)(N:ℕ)(hN:0<N):
    rdBernoulliCountExpectation p N (fun j=>((j:ℝ)/(N:ℝ)-p)^2)=p*(1-p)/(N:ℝ):=by
  have hN':(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have H:(fun j:ℕ=>((j:ℝ)/(N:ℝ)-p)^2)=
      (fun j:ℕ=>(1/(N:ℝ)^2)*(j:ℝ)^2+(-2*p/(N:ℝ))*(j:ℝ)+p^2):=by
        funext j;field_simp [hN'];ring
  rw [H,rd_bernoulli_count_add,rd_bernoulli_count_add,rd_bernoulli_count_smul,rd_bernoulli_count_smul,
    rd_bernoulli_count_second,rd_bernoulli_count_first,rd_bernoulli_count_constant]
  field_simp [hN'];ring

/-- Elementary Bernstein approximation with a freely chosen smoothing
radius. This uses the true finite binomial variance, avoiding any
measure or probability convergence import. -/
theorem rd_bernstein_scalar_error (p M δ:ℝ)(hp:0≤p)(hp1:p≤1)(hM:0≤M)(hδ:0<δ)
    (N:ℕ)(hN:0<N)(f:ℝ→ℝ)
    (hLip:∀ x y:ℝ,0≤x→x≤1→0≤y→y≤1→|f x-f y|≤M*|x-y|):
    |rdBernoulliCountExpectation p N (fun j=>f ((j:ℝ)/(N:ℝ)))-f p|≤
      M*(δ+p*(1-p)/(4*δ*(N:ℝ))):=by
  have hN':0<(N:ℝ):=by exact_mod_cast hN
  let F:=fun j:ℕ=>f ((j:ℝ)/(N:ℝ))
  let G:=fun j:ℕ=>M*(δ+((j:ℝ)/(N:ℝ)-p)^2/(4*δ))
  have H:∀ j:ℕ,j≤N → |F j-f p|≤G j:=by
    intro j hj
    have hx:0≤(j:ℝ)/(N:ℝ):=by positivity
    have hx1:(j:ℝ)/(N:ℝ)≤1:=(div_le_one₀ hN').mpr (by exact_mod_cast hj)
    have HH:=hLip ((j:ℝ)/(N:ℝ)) p hx hx1 hp hp1
    have Habs:|(j:ℝ)/(N:ℝ)-p|≤δ+((j:ℝ)/(N:ℝ)-p)^2/(4*δ):=by
      let u:=|(j:ℝ)/(N:ℝ)-p|
      have hu:u^2=((j:ℝ)/(N:ℝ)-p)^2:=sq_abs _
      rw [←hu]
      change u≤δ+u^2/(4*δ)
      have HH:4*δ*(u-δ)≤u^2:=by nlinarith [sq_nonneg (u-2*δ)]
      have HH':u-δ≤u^2/(4*δ):=(le_div_iff₀ (mul_pos (by norm_num) hδ)).mpr (by linarith)
      linarith
    exact HH.trans (mul_le_mul_of_nonneg_left Habs hM)
  have HH:=rd_bernoulli_count_mono_support p hp hp1 N F (fun j=>f p+G j)
    (fun j hj=>by have H:=(abs_le.mp (H j hj)).2;linarith)
  have HL:=rd_bernoulli_count_mono_support p hp hp1 N (fun _=>f p) (fun j=>F j+G j)
    (fun j hj=>by have H:=(abs_le.mp (H j hj)).1;linarith)
  rw [rd_bernoulli_count_add,rd_bernoulli_count_constant] at HH
  rw [rd_bernoulli_count_constant,rd_bernoulli_count_add] at HL
  have HG:rdBernoulliCountExpectation p N G=M*(δ+p*(1-p)/(4*δ*(N:ℝ))):=by
    unfold G
    rw [rd_bernoulli_count_smul,rd_bernoulli_count_add,rd_bernoulli_count_constant]
    have H:(fun j:ℕ=>((j:ℝ)/(N:ℝ)-p)^2/(4*δ))=(fun j:ℕ=>((4*δ)⁻¹)*((j:ℝ)/(N:ℝ)-p)^2):=by funext j;ring
    rw [H,rd_bernoulli_count_smul,rd_bernoulli_normalized_variance p N hN]
    congr 1
    ring
  rw [HG] at HH HL
  change |rdBernoulliCountExpectation p N F-f p|≤_
  rw [abs_le];constructor <;> linarith

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_bernoulli_count_first
#print axioms RubinsteinDuke.rd_bernoulli_count_second
#print axioms RubinsteinDuke.rd_bernoulli_normalized_variance
#print axioms RubinsteinDuke.rd_bernstein_scalar_error
