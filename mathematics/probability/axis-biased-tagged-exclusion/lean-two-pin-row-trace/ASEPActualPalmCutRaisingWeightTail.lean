import ASEPActualPalmCutRaisingPlateauBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualCutoffPolynomialFourUniform (γ c C:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C):
    ∃ K:ℝ,0<K∧∀n:ℕ,((n:ℝ)+1)^4*(C*actualVacancyCutoffDelta γ c n)≤K:=by
  obtain ⟨M,hM,hp⟩:=actualCutoffPolynomialAbsorbed 4 γ c hγ hc
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro n
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have H:=hp n
  change x^(4:ℝ)*Real.exp (-c*x^γ)≤M/x^2 at H
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
  have H':x^4*Real.exp (-c*x^γ)≤M:=H.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hM.le (show 0≤x^2-1 by nlinarith)]))
  change x^4*(C*Real.exp (-c*x^γ))≤C*M
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left H' hC.le

theorem actualPalmCutWeightUniform (A γ c C:ℝ) (hA:0≤A) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃ K:ℝ≥0∞,K≠⊤∧∀m:ℕ,
      let r:=C*actualVacancyCutoffDelta γ c (m+1)
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      r≤1→s≤1→actualPalmCutAdjacentWeight m A r s≤K:=by
  obtain ⟨M,hM,hP⟩:=actualCutoffPolynomialFourUniform γ c C hγ hc hC
  let L:=3+2*|Real.log C|+2*c
  refine ⟨ENNReal.ofReal (3*(108*A+4*108*M+4*(9*15*36000*L*M))),ENNReal.ofReal_ne_top,?_⟩
  intro m r s hr1 hs1
  let x:ℝ:=(m:ℝ)+2
  let y:ℝ:=(m:ℝ)+3
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hy:1≤y:=by unfold y;linarith [show 0≤(m:ℝ) by positivity]
  have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hxr:x^4*r≤M:=by simpa [x,r,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using hP (m+1)
  have hys:y^4*s≤M:=by simpa [y,s,Nat.cast_add,add_assoc,show (2:ℝ)+1=3 by norm_num] using hP (m+2)
  have h1:((m+1:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have h2:((m+1:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have h3:((m+2:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have hlog:=actualAnchorCutoffTailLogs γ c C hγ hγ1 hc hC m s rfl hs1
  change 0≤Real.log (2+((m+2:ℕ):ℝ)/s^2) ∧ Real.log (2+((m+2:ℕ):ℝ)/s^2)≤L*y ∧
    0≤Real.log (2+((m+2:ℕ):ℝ)/s) ∧ Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y ∧ _ at hlog
  have hlog0:0≤Real.log (2+((m+2:ℕ):ℝ)/s):=hlog.2.2.1
  have hlogle:Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y:=hlog.2.2.2.1
  have hL:0≤L:=by unfold L;positivity
  have hrpi:r/Real.pi≤r:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  have hrp2:(r/Real.pi)^2≤r:=by nlinarith [sq_le_sq₀ (show 0≤r/Real.pi by positivity) hr0.le |>.2 hrpi]
  have hxx:x≤x^4:=by simpa using pow_le_pow_right₀ hx (show 1≤4 by decide)
  have hparent:((m+1:ℕ):ℝ)*(r/Real.pi)^2≤M:=
    (mul_le_mul h1 hrp2 (by positivity) (by positivity)).trans ((mul_le_mul_of_nonneg_right hxx hr0.le).trans hxr)
  have hchild:((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)*s*Real.log (2+((m+2:ℕ):ℝ)/s)*((m+2:ℕ):ℝ)≤L*M:=by
    calc
      _≤y*y*s*(L*y)*y:=by gcongr
      _=L*(y^4*s):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hys hL
  unfold actualPalmCutAdjacentWeight actualPalmCutTraceWeight actualPalmCutTraceLowWeight
  simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
  rw [←ENNReal.ofReal_pow (by positivity)]
  repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [hparent,hchild]

#print axioms actualPalmCutWeightUniform
end
end ASEPTwoPin
