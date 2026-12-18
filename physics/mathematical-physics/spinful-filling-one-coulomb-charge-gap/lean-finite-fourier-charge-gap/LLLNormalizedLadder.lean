import LLLOscillatorLadder

namespace LLLCharge
noncomputable section

def oscStep (n : ℕ) : ℝ := Real.sqrt (((n:ℝ)+1)/2)

theorem osc_norm_ratio (n : ℕ) :
    oscillatorNorm (n+1) = oscStep n * oscillatorNorm n := by
  have h := oscillatorNorm_pos n
  have j := oscillatorNorm_pos (n+1)
  have s : 0≤oscStep n := Real.sqrt_nonneg _
  have hs : oscStep n ^2=((n:ℝ)+1)/2 := by unfold oscStep; exact Real.sq_sqrt (by positivity)
  have hq (k : ℕ) : oscillatorNorm k ^2 = Real.sqrt Real.pi * (k.factorial : ℝ) / 2^k := by
    unfold oscillatorNorm
    exact Real.sq_sqrt (by positivity)
  have E : oscillatorNorm (n+1)^2 = (oscStep n * oscillatorNorm n)^2 := by
    rw [mul_pow,hs,hq,hq,Nat.factorial_succ,pow_succ]
    push_cast
    ring
  have E' := congrArg Real.sqrt E
  rwa [Real.sqrt_sq j.le, Real.sqrt_sq (mul_nonneg s h.le)] at E'

theorem osc_pos_ladder (n : ℕ) (x : ℝ) :
    x*oscillator (n+1) x =
      oscStep (n+1)*oscillator (n+2) x + oscStep n*oscillator n x := by
  have H := p_ladder (n := n) x
  have h0 := (oscillatorNorm_pos n).ne'
  have s0 : oscStep n ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have s1 : oscStep (n+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have S : oscStep n ^2=((n:ℝ)+1)/2 := by unfold oscStep; exact Real.sq_sqrt (by positivity)
  unfold oscillator
  change x*(P (n+1) x*Real.exp (-x^2/2)/oscillatorNorm (n+1)) = _
  rw [osc_norm_ratio (n+1),osc_norm_ratio n]
  change _ = oscStep (n+1)*(P (n+2) x*Real.exp (-x^2/2)/
    (oscStep (n+1)*(oscStep n*oscillatorNorm n))) +
    oscStep n*(P n x*Real.exp (-x^2/2)/oscillatorNorm n)
  rw [H]
  field_simp
  push_cast
  ring_nf
  rw [S]
  ring

theorem osc_pos_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (oscillator (n+1))
      (oscStep n*oscillator n x-oscStep (n+1)*oscillator (n+2) x) x := by
  have H := (unnormalised_osc_deriv n x).div_const (oscillatorNorm (n+1))
  have S : oscStep n ^2=((n:ℝ)+1)/2 := by unfold oscStep; exact Real.sq_sqrt (by positivity)
  have E : ((↑(n+1):ℝ)*P n x*Real.exp (-x^2/2))/oscillatorNorm (n+1) =
      2*oscStep n*oscillator n x := by
    rw [osc_norm_ratio]
    have hs : oscStep n ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hn := (oscillatorNorm_pos n).ne'
    change _ = 2*oscStep n*(P n x*Real.exp (-x^2/2)/oscillatorNorm n)
    field_simp
    push_cast
    ring_nf
    rw [S]
    ring
  have H' : (((↑(n+1):ℝ) * P n x - x*P (n+1) x)*Real.exp (-x^2/2)) / oscillatorNorm (n+1) =
    oscStep n*oscillator n x-oscStep (n+1)*oscillator (n+2) x := by
    rw [sub_mul,sub_div,mul_assoc _ (P n x),← mul_assoc _ (P n x),E]
    rw [mul_assoc x, mul_div_assoc]
    change 2*oscStep n*oscillator n x - x*oscillator (n+1) x = _
    rw [osc_pos_ladder]
    ring
  rwa [H'] at H

#print axioms osc_pos_ladder
#print axioms osc_pos_derivative
end
end LLLCharge

namespace LLLCharge
noncomputable section

theorem osc_zero_mul (x : ℝ) :
    x*oscillator 0 x = oscStep 0*oscillator 1 x := by
  have E := osc_norm_ratio 0
  have h0 := (oscillatorNorm_pos 0).ne'
  have s0 : oscStep 0 ≠ 0 := by unfold oscStep; positivity
  have P0 : P 0 x = 1 := by simp [P,GinibreWall.pN,GinibreWall.herm]
  have P1 : P 1 x = x := by
    have hs : 0<GinibreWall.sN 1 := by unfold GinibreWall.sN; positivity
    unfold P GinibreWall.pN
    rw [show GinibreWall.herm 1 = Polynomial.X by simp [GinibreWall.herm]]
    simp only [pow_one,Polynomial.eval_X]
    field_simp
  unfold oscillator
  change x*(P 0 x*Real.exp (-x^2/2)/oscillatorNorm 0) =
    oscStep 0*(P 1 x*Real.exp (-x^2/2)/oscillatorNorm 1)
  rw [P0,P1,E]
  field_simp

theorem oscillator_derivative_all (n : ℕ) (x : ℝ) :
    HasDerivAt (oscillator n)
      ((if n=0 then 0 else oscStep (n-1)*oscillator (n-1) x) -
        oscStep n*oscillator (n+1) x) x := by
  cases n with
  | zero =>
    rw [if_pos rfl,zero_sub,← osc_zero_mul,← neg_mul]
    have P0 (y : ℝ) : P 0 y=1 := by simp [P,GinibreWall.pN,GinibreWall.herm]
    have E (y : ℝ) : oscillator 0 y = Real.exp (-y^2/2)/oscillatorNorm 0 := by
      change P 0 y*Real.exp (-y^2/2)/oscillatorNorm 0 = _
      rw [P0,one_mul]
    rw [show oscillator 0 = (fun y => Real.exp (-y^2/2)/oscillatorNorm 0) from funext E]
    convert (((((hasDerivAt_id x).pow 2).neg.div_const (2:ℝ)).exp).div_const
      (oscillatorNorm 0)) using 1
    norm_num [id]
    ring
  | succ n => simpa using osc_pos_derivative n x

#print axioms oscillator_derivative_all
end
end LLLCharge
