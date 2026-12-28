import ASEPActualVacancyLowRecovery
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualVacancyCutoffDelta (γ c:ℝ) (n:ℕ):ℝ:=Real.exp (-c*((n:ℝ)+1)^γ)

theorem actualVacancyCutoffDelta_pos (γ c:ℝ) (n:ℕ):0<actualVacancyCutoffDelta γ c n:=Real.exp_pos _
theorem actualVacancyCutoffDelta_le_one (γ c:ℝ) (hc:0≤c) (n:ℕ):actualVacancyCutoffDelta γ c n≤1:=by
  unfold actualVacancyCutoffDelta
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity)

theorem actualVacancyCutoffLogBound (γ c:ℝ) (_hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (n:ℕ):
    Real.log (2+((n+1:ℕ):ℝ)/actualVacancyCutoffDelta γ c n)≤(3+c)*((n:ℝ)+1):=by
  let x:ℝ:=(n:ℝ)+1
  let δ:=actualVacancyCutoffDelta γ c n
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hδ:0<δ:=actualVacancyCutoffDelta_pos _ _ _
  have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ hc.le _
  have h:Real.log (2+x/δ)≤Real.log ((2+x)/δ):=by
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ hδ).2
    have he:(2+x/δ)*δ=2*δ+x:=by field_simp
    rw [he];linarith
  rw [Real.log_div (by positivity:2+x≠0) hδ.ne'] at h
  have hl:Real.log (2+x)≤1+x:=by linarith [Real.log_le_sub_one_of_pos (show 0<2+x by positivity)]
  have hpow:x^γ≤x:=by simpa using Real.rpow_le_rpow_of_exponent_le hx hγ1
  have hdc:Real.log δ= -c*x^γ:=by unfold δ actualVacancyCutoffDelta x;rw [Real.log_exp]
  rw [hdc] at h
  push_cast
  change Real.log (2+x/δ)≤_
  change _≤(3+c)*x
  nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]

theorem actualVacancyCutoffUniformCoefficients (γ c:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c):
    ∃ K:ℝ,0<K ∧ ∀ n:ℕ,
      let δ:=actualVacancyCutoffDelta γ c n
      ((n:ℝ)+1)^4*δ≤K ∧
      ((n:ℝ)+1)^2*δ^2≤K ∧
      ((n:ℝ)+1)^3*δ≤K ∧
      ((n:ℝ)+1)^2*δ^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2≤(3+c)^2*K:=by
  obtain ⟨K,hK,h⟩:=actualCutoffPolynomialAbsorbed 4 γ c hγ hc
  refine ⟨K,hK,?_⟩
  intro n δ
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hd:0<δ:=actualVacancyCutoffDelta_pos _ _ _
  have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ hc.le _
  have h4:x^4*δ≤K:=by
    have hh:=h n
    change x^(4:ℝ)*δ≤K/x^2 at hh
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
    apply hh.trans
    exact (div_le_iff₀ (sq_pos_of_pos hx0)).2 (by nlinarith [mul_nonneg hK.le (show 0≤x^2-1 by nlinarith)])
  refine ⟨h4,?_,?_,?_⟩
  · apply le_trans _ h4
    have hδsq:δ^2≤δ:=by nlinarith
    calc
      x^2*δ^2≤x^2*δ:=mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)
      _≤x^4*δ:=mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg x) (show 0≤x^2-1 by nlinarith)]) hd.le
  · apply le_trans _ h4
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (show 0≤x^3 by positivity) (show 0≤x-1 by linarith)]) hd.le
  · have hlog:=actualVacancyCutoffLogBound γ c hγ hγ1 hc n
    push_cast at hlog
    change Real.log (2+x/δ)≤(3+c)*x at hlog
    have hlog0:0≤Real.log (2+x/δ):=by apply Real.log_nonneg;linarith [show 0≤x/δ by positivity]
    have hh:=(sq_le_sq₀ hlog0 (by positivity)).2 hlog
    push_cast
    change x^2*δ^2*(Real.log (2+x/δ))^2≤_
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    have hδsq:δ^2≤δ:=by nlinarith
    have h4':x^4*δ^2≤K:=(mul_le_mul_of_nonneg_left hδsq (by positivity)).trans h4
    nlinarith [mul_le_mul_of_nonneg_left h4' (sq_nonneg (3+c))]

#print axioms actualVacancyCutoffLogBound
#print axioms actualVacancyCutoffUniformCoefficients
end
end ASEPTwoPin
