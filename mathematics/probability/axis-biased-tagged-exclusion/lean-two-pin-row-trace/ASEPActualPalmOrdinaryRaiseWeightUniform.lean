import ASEPActualPalmOrdinaryRaisePlateauBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualOrdinaryPinWeightsUniform (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃ K:ℝ≥0∞,K≠⊤∧∀m:ℕ,
      let r:=C*actualVacancyCutoffDelta γ c (m+1)
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      r≤1→s≤1→actualOrdinaryPinLowParentWeight m r≤K∧actualOrdinaryPinLowChildWeight m s≤K:=by
  obtain ⟨M,hM,hp⟩:=actualCutoffPolynomialAbsorbed 5 γ c hγ hc
  have hP (n:ℕ):((n:ℝ)+1)^5*(C*actualVacancyCutoffDelta γ c n)≤C*M:=by
    let x:ℝ:=(n:ℝ)+1
    have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
    have H:=hp n
    change x^(5:ℝ)*Real.exp (-c*x^γ)≤M/x^2 at H
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
    have H':x^5*Real.exp (-c*x^γ)≤M:=H.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hM.le (show 0≤x^2-1 by nlinarith)]))
    change x^5*(C*Real.exp (-c*x^γ))≤C*M
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left H' hC.le
  let L:=3+2*|Real.log C|+2*c
  let K0:=2+98*(C*M)+8*15*36000*L*(C*M)
  refine ⟨ENNReal.ofReal K0,ENNReal.ofReal_ne_top,?_⟩
  intro m r s hr1 hs1
  let x:ℝ:=(m:ℝ)+2
  let y:ℝ:=(m:ℝ)+3
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hy:1≤y:=by unfold y;linarith [show 0≤(m:ℝ) by positivity]
  have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hxr:x^5*r≤C*M:=by simpa [x,r,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using hP (m+1)
  have hys:y^5*s≤C*M:=by simpa [y,s,Nat.cast_add,add_assoc,show (2:ℝ)+1=3 by norm_num] using hP (m+2)
  have h1:((m+1:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have h2:((m+1:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have h3:((m+2:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have hlog:=actualAnchorCutoffTailLogs γ c C hγ hγ1 hc hC m s rfl hs1
  change 0≤Real.log (2+((m+2:ℕ):ℝ)/s^2) ∧ Real.log (2+((m+2:ℕ):ℝ)/s^2)≤L*y ∧
    0≤Real.log (2+((m+2:ℕ):ℝ)/s) ∧ Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y ∧ _ at hlog
  have hlog0:0≤Real.log (2+((m+2:ℕ):ℝ)/s):=hlog.2.2.1
  have hlogle:Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y:=hlog.2.2.2.1
  have hL:0≤L:=by unfold L;positivity
  have hxx:x^2≤x^5:=pow_le_pow_right₀ hx (by decide)
  have hyy:y≤y^5:=by simpa using pow_le_pow_right₀ hy (show 1≤5 by decide)
  have hparent:((m+1:ℕ):ℝ)^2*r^2≤C*M:=by
    calc
      _≤x^2*r:=by gcongr; nlinarith
      _≤x^5*r:=by gcongr
      _≤_:=hxr
  have hchild0:((m+1:ℕ):ℝ)*s^2≤C*M:=by
    calc
      _≤y*s:=by gcongr;nlinarith
      _≤y^5*s:=by gcongr
      _≤_:=hys
  have hchild:((m+1:ℕ):ℝ)^2*((m+2:ℕ):ℝ)*s*Real.log (2+((m+2:ℕ):ℝ)/s)*((m+2:ℕ):ℝ)≤L*(C*M):=by
    calc
      _≤y^2*y*s*(L*y)*y:=by gcongr
      _=L*(y^5*s):=by ring
      _≤_:=by gcongr
  constructor
  · unfold actualOrdinaryPinLowParentWeight
    simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
    rw [←ENNReal.ofReal_pow (by positivity)]
    repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold K0
    have hh:0≤8*15*36000*L*(C*M):=by positivity
    nlinarith [hparent]
  · unfold actualOrdinaryPinLowChildWeight actualPalmCutTraceLowWeight
    simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
    repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold K0
    nlinarith [hchild0,hchild]

#print axioms actualOrdinaryPinWeightsUniform
end
end ASEPTwoPin
