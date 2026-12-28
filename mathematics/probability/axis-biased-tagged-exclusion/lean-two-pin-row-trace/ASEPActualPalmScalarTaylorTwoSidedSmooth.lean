import ASEPActualPalmScalarTaylorRemainderSmooth
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarTaylorRemainderTwoSidedSmooth (F:ℝ→ℝ) (t y:ℝ) (ht:0<t) (hy:|y|<t)
    (hF:∀x>0,ContDiffAt ℝ (↑(⊤ : ℕ∞)) F x) (m:ℕ) (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (hDer:∀n:ℕ,∀x>0,|iteratedDeriv n F x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ)) (k:ℕ):
    |F (t+y)-∑n∈Finset.range k,iteratedDeriv n F t/(n.factorial:ℝ)*y^n|≤
      K*actualPalmTaylorEnvelope m (C*|y|) k:=by
  by_cases h:0≤y
  · simpa [abs_of_nonneg h] using actualPalmScalarTaylorRemainderForwardSmooth F t (t+y) (by linarith)
      (fun x hx=>hF x (lt_of_lt_of_le ht hx.1)) m C K hC hK
      (fun n x hx=>hDer n x (lt_of_lt_of_le ht hx.1)) k
  · have hn:y≤0:=le_of_not_ge h
    let G:ℝ→ℝ:=fun x=>F (-x)
    have hg:∀x∈Icc (-t) (-(t+y)),ContDiffAt ℝ (↑(⊤ : ℕ∞)) G x:=by
      intro x hx
      exact (hF (-x) (by rw [abs_of_nonpos hn] at hy; linarith [hx.2])).comp x (contDiffAt_id.neg)
    have he:∀n x, iteratedDeriv n G x=(-1:ℝ)^n*iteratedDeriv n F (-x):=by
      intro n x
      simpa [G,smul_eq_mul] using iteratedDeriv_comp_neg n F x
    have hgd:∀n:ℕ,∀x∈Icc (-t) (-(t+y)),|iteratedDeriv n G x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ):=by
      intro n x hx
      rw [he,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      exact hDer n (-x) (by rw [abs_of_nonpos hn] at hy; linarith [hx.2])
    have H:=actualPalmScalarTaylorRemainderForwardSmooth G (-t) (-(t+y)) (by linarith) hg m C K hC hK hgd k
    have ee:-(t+y)- -t= -y:=by ring
    rw [ee] at H
    have hs:(∑n∈Finset.range k,iteratedDeriv n G (-t)/(n.factorial:ℝ)*(-y)^n)=
        ∑n∈Finset.range k,iteratedDeriv n F t/(n.factorial:ℝ)*y^n:=by
      apply Finset.sum_congr rfl
      intro n _
      rw [he,neg_neg]
      rw [neg_eq_neg_one_mul y,mul_pow]
      have hpow:(-1:ℝ)^n*(-1:ℝ)^n=1:=by rw [←mul_pow]; norm_num
      calc
        _= ((-1:ℝ)^n*(-1:ℝ)^n)*(iteratedDeriv n F t/(n.factorial:ℝ)*y^n):=by ring
        _=_:=by rw [hpow,one_mul]
    rw [hs] at H
    simpa [G,abs_of_nonpos hn] using H
#print axioms actualPalmScalarTaylorRemainderTwoSidedSmooth
end
end ASEPTwoPin
