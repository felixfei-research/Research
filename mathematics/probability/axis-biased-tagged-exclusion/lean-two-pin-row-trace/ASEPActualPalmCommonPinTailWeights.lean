import ASEPActualPalmCommonPinLowGraphSummability
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCommonPinTailWeights (A γ c C ρ:ℝ) (hA:0≤A) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (v:Fin 2→ℝ):
    ∃K:ℝ≥0∞,K≠⊤∧∀ m:ℕ,
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      s≤1→
      (4*ENNReal.ofReal (A^2)*actualCommonHighChildWeight (m+1) s ρ v/((m+1:ℕ):ℝ≥0∞)^2≤K)∧
        actualCommonSeparatedWeight (m+1) s ρ v≤K:=by
  obtain ⟨M,hM,hp⟩:=actualCutoffPolynomialAbsorbed 6 γ c hγ hc
  have hP (n:ℕ):((n:ℝ)+1)^6*(C*actualVacancyCutoffDelta γ c n)≤C*M:=by
    let x:ℝ:=(n:ℝ)+1
    have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
    have H:=hp n
    change x^(6:ℝ)*Real.exp (-c*x^γ)≤M/x^2 at H
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
    have H':x^6*Real.exp (-c*x^γ)≤M:=H.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hM.le (show 0≤x^2-1 by nlinarith)]))
    change x^6*(C*Real.exp (-c*x^γ))≤C*M
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left H' hC.le
  let L:=3+2*|Real.log C|+2*c
  let S:=(driftSpeed ρ v)^2
  have hS:0≤S:=sq_nonneg _
  have hL:0≤L:=by unfold L;positivity
  let K:=ENNReal.ofReal (1920*A^2*S*L+32*80*36000*S*L*(C*M))
  refine ⟨K,ENNReal.ofReal_ne_top,?_⟩
  intro m s hs1
  let y:ℝ:=(m:ℝ)+3
  have hy:1≤y:=by unfold y;linarith [show 0≤(m:ℝ) by positivity]
  have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hys:y^6*s≤C*M:=by simpa [y,s,Nat.cast_add,add_assoc,show (2:ℝ)+1=3 by norm_num] using hP (m+2)
  have hlog:=actualAnchorCutoffTailLogs γ c C hγ hγ1 hc hC m s rfl hs1
  change 0≤Real.log (2+((m+2:ℕ):ℝ)/s^2) ∧ Real.log (2+((m+2:ℕ):ℝ)/s^2)≤L*y ∧
    0≤Real.log (2+((m+2:ℕ):ℝ)/s) ∧ Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y ∧ _ at hlog
  have hl0:=hlog.2.2.1
  have hl:=hlog.2.2.2.1
  have hy2:y≤3*((m+1:ℕ):ℝ):=by push_cast;unfold y;linarith [show 0≤(m:ℝ) by positivity]
  have hm1:((m+1:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have hm2:((m+2:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  constructor
  · unfold actualCommonHighChildWeight K
    simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
    repeat first | rw [←ENNReal.ofReal_pow (by positivity)] | rw [←ENNReal.ofReal_mul (by positivity)]
    rw [←ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity)).2
    have hLL:Real.log (2+((m+2:ℕ):ℝ)/s)≤3*L*((m+1:ℕ):ℝ):=hl.trans (by nlinarith [mul_le_mul_of_nonneg_left hy2 hL])
    have hh:=mul_le_mul_of_nonneg_left hLL (show 0≤640*A^2*S*((m+1:ℕ):ℝ) by positivity)
    have hrest:0≤32*80*36000*S*L*(C*M)*((m+1:ℕ):ℝ)^2:=by positivity
    nlinarith
  · unfold actualCommonSeparatedWeight K
    simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
    repeat first | rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hb:((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)^2*s*Real.log (2+((m+2:ℕ):ℝ)/s)≤L*(C*M):=by
      calc
        _≤y*y^2*s*(L*y):=by gcongr
        _=L*(y^4*s):=by ring
        _≤L*(y^6*s):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (show 4≤6 by decide)) hs0.le) hL
        _≤_:=by gcongr
    have hh:=mul_le_mul_of_nonneg_left hb (show 0≤32*80*36000*S by positivity)
    have hp:0≤1920*A^2*S*L:=by positivity
    nlinarith

#print axioms actualCommonPinTailWeights
end
end ASEPTwoPin
