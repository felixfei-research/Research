import RubinsteinDukeNativeWordBracket
open scoped BigOperators
namespace RubinsteinDuke

theorem rd_poisson_count_square_shift (lam:ℝ)(k:ℕ):
    ((k+1:ℕ):ℝ)^2*rdPoissonMass lam (k+1)=lam*((k:ℝ)+1)*rdPoissonMass lam k:=by
  have h:((k+1:ℕ):ℝ)*rdPoissonMass lam (k+1)=lam*rdPoissonMass lam k:=by
    unfold rdPoissonMass
    rw [← mul_div_assoc,rdPoisson_count_shift,mul_div_assoc]
  rw [pow_two,mul_assoc,h]
  push_cast
  ring

theorem rd_poisson_count_square_summable (lam:ℝ):
    Summable (fun k:ℕ=>(k:ℝ)^2*rdPoissonMass lam k):=by
  rw [← summable_nat_add_iff 1]
  simp_rw [rd_poisson_count_square_shift]
  have h:=((rdPoissonCount_summable lam).add (rdPoissonMass_summable lam)).mul_left lam
  convert h using 1
  funext k
  ring

theorem rd_poisson_count_square_mean (lam:ℝ)(hlam:0≤lam):
    (∑' k:ℕ,(k:ℝ)^2*rdPoissonMass lam k)=lam^2+lam:=by
  rw [(rd_poisson_count_square_summable lam).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul,zero_add]
  simp_rw [rd_poisson_count_square_shift]
  have H:∀ k:ℕ,lam*((k:ℝ)+1)*rdPoissonMass lam k=
      lam*((k:ℝ)*rdPoissonMass lam k+rdPoissonMass lam k):=by intro k;ring
  simp_rw [H]
  rw [tsum_mul_left,Summable.tsum_add (rdPoissonCount_summable lam) (rdPoissonMass_summable lam),
    rdPoissonCount_mean lam hlam,rdPoissonMass_total lam hlam]
  ring

theorem rd_poisson_count_variance_summable (lam:ℝ):
    Summable (fun k:ℕ=>rdPoissonMass lam k*((k:ℝ)-lam)^2):=by
  have h:=((rd_poisson_count_square_summable lam).sub ((rdPoissonCount_summable lam).mul_left (2*lam))).add
    ((rdPoissonMass_summable lam).mul_left (lam^2))
  convert h using 1
  funext k
  ring

theorem rd_poisson_count_variance (lam:ℝ)(hlam:0≤lam):
    (∑' k:ℕ,rdPoissonMass lam k*((k:ℝ)-lam)^2)=lam:=by
  have H:∀ k:ℕ,rdPoissonMass lam k*((k:ℝ)-lam)^2=
    ((k:ℝ)^2*rdPoissonMass lam k-(2*lam)*((k:ℝ)*rdPoissonMass lam k))+
      lam^2*rdPoissonMass lam k:=by intro k;ring
  simp_rw [H]
  rw [Summable.tsum_add ((rd_poisson_count_square_summable lam).sub ((rdPoissonCount_summable lam).mul_left (2*lam)))
      ((rdPoissonMass_summable lam).mul_left (lam^2)),
      Summable.tsum_sub (rd_poisson_count_square_summable lam) ((rdPoissonCount_summable lam).mul_left (2*lam)),
      tsum_mul_left,tsum_mul_left,rd_poisson_count_square_mean lam hlam,rdPoissonCount_mean lam hlam,
      rdPoissonMass_total lam hlam]
  ring

noncomputable def rdPoissonCountDeviation (lam c:ℝ):ℝ:=
    ∑' k:ℕ,rdPoissonMass lam k*(if c < |(k:ℝ)-lam| then 1 else 0)

theorem rd_poisson_count_chebyshev (lam c:ℝ)(hlam:0≤lam)(hc:0<c):
    rdPoissonCountDeviation lam c≤lam/c^2:=by
  let F:=fun k:ℕ=>if c < |(k:ℝ)-lam| then (1:ℝ) else 0
  have HF:∀ k,0≤F k ∧ F k≤1:=by intro k;unfold F;split_ifs <;> norm_num
  have sf:=rd_poisson_weighted_bounded_summable lam hlam F HF
  have sv:Summable (fun k:ℕ=>rdPoissonMass lam k*((k:ℝ)-lam)^2/c^2):=
    (rd_poisson_count_variance_summable lam).div_const _
  have H:∀ k,rdPoissonMass lam k*F k≤rdPoissonMass lam k*((k:ℝ)-lam)^2/c^2:=by
    intro k
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (rdPoissonMass_nonnegative lam hlam k)
    unfold F
    split_ifs with h
    · rw [le_div_iff₀ (pow_pos hc _),one_mul]
      calc
        c^2≤|(k:ℝ)-lam|^2:=pow_le_pow_left₀ hc.le h.le _
        _=((k:ℝ)-lam)^2:=sq_abs _
    · positivity
  have HH:=Summable.tsum_le_tsum H sf sv
  rw [tsum_div_const,rd_poisson_count_variance lam hlam] at HH
  exact HH

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_poisson_count_square_mean
#print axioms RubinsteinDuke.rd_poisson_count_variance
#print axioms RubinsteinDuke.rd_poisson_count_chebyshev
