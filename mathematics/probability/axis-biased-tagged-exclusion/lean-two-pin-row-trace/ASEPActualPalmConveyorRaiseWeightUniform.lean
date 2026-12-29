import ASEPActualPalmConveyorRaisePlateauBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualPalmConveyorRaiseWeightUniform (A γ c C:ℝ) (_hA:0≤A) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃ K:ℝ≥0∞,K≠⊤∧∀m:ℕ,
      let r:=C*actualVacancyCutoffDelta γ c (m+1)
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      r≤1→s≤1→actualPalmConveyorRaiseAdjacentWeight m A r s≤K:=by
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
  let K0:=3*(8*A^2+4*16*(C*M)+4*(2*(7+3*4608^2)*(2*(C*M)+16*15*36000*L*(C*M))))
  refine ⟨ENNReal.ofReal K0,ENNReal.ofReal_ne_top,?_⟩
  intro m r s hr1 hs1
  let x:ℝ:=(m:ℝ)+2
  let y:ℝ:=(m:ℝ)+3
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hy:1≤y:=by unfold y;linarith [show 0≤(m:ℝ) by positivity]
  have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hxr:x^6*r≤C*M:=by simpa [x,r,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using hP (m+1)
  have hys:y^6*s≤C*M:=by simpa [y,s,Nat.cast_add,add_assoc,show (2:ℝ)+1=3 by norm_num] using hP (m+2)
  have h1:((m+1:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have h2:((m+1:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have h3:((m+2:ℕ):ℝ)≤y:=by push_cast;unfold y;linarith
  have hlog:=actualAnchorCutoffTailLogs γ c C hγ hγ1 hc hC m s rfl hs1
  change 0≤Real.log (2+((m+2:ℕ):ℝ)/s^2) ∧ Real.log (2+((m+2:ℕ):ℝ)/s^2)≤L*y ∧
    0≤Real.log (2+((m+2:ℕ):ℝ)/s) ∧ Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y ∧ _ at hlog
  have hlog0:0≤Real.log (2+((m+2:ℕ):ℝ)/s):=hlog.2.2.1
  have hlogle:Real.log (2+((m+2:ℕ):ℝ)/s)≤L*y:=hlog.2.2.2.1
  have hL:0≤L:=by unfold L;positivity
  have hxx:x^2≤x^6:=pow_le_pow_right₀ hx (by decide)
  have hyy:y^2≤y^6:=pow_le_pow_right₀ hy (by decide)
  have hrpi:r/Real.pi≤r:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  have hspi:s/Real.pi≤s:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  have hparent:((m+1:ℕ):ℝ)^2*(r/Real.pi)≤C*M:=by
    calc
      _≤x^2*r:=by gcongr
      _≤x^6*r:=by gcongr
      _≤_:=hxr
  have hchild0:((m+1:ℕ):ℝ)^2*(s/Real.pi)≤C*M:=by
    calc
      _≤y^2*s:=by gcongr
      _≤y^6*s:=by gcongr
      _≤_:=hys
  have hchild:((m+1:ℕ):ℝ)^3*((m+2:ℕ):ℝ)*s*Real.log (2+((m+2:ℕ):ℝ)/s)*((m+2:ℕ):ℝ)≤L*(C*M):=by
    calc
      _≤y^3*y*s*(L*y)*y:=by gcongr
      _=L*(y^6*s):=by ring
      _≤_:=by gcongr
  have hrow:actualPureConveyorRowPairWeight (m+1)≤(2*(7+3*4608^2):ℝ≥0∞)*((m+1:ℕ):ℝ≥0∞)^2:=by
    have hl:(1:ℝ≥0∞)≤((m+1:ℕ):ℝ≥0∞)^2:=by
      have hh:(1:ℝ≥0∞)≤((m+1:ℕ):ℝ≥0∞):=by exact_mod_cast (by omega:1≤m+1)
      simpa only [pow_two,one_mul] using mul_le_mul' hh hh
    unfold actualPureConveyorRowPairWeight
    calc
      _≤2*(3*(2*((m+1:ℕ):ℝ≥0∞)^2+(4608:ℝ≥0∞)^2*((m+1:ℕ):ℝ≥0∞)^2)+((m+1:ℕ):ℝ≥0∞)^2):=by
        gcongr
        simpa using mul_le_mul_left' hl ((4608:ℝ≥0∞)^2)
      _=_:=by ring
  unfold actualPalmConveyorRaiseAdjacentWeight actualPalmConveyorRaiseLowParentWeight actualPalmConveyorRaiseHighWeight actualConveyorRaiseChildWeight
  apply (mul_le_mul_left' (add_le_add_left (mul_le_mul_left' (mul_le_mul_right' hrow (ENNReal.ofReal (2*(s/Real.pi))+16*actualPalmCutTraceLowWeight m s)) 4) (8*ENNReal.ofReal (A^2)+4*(8*((m+1:ℕ):ℝ≥0∞)^2*ENNReal.ofReal (2*(r/Real.pi))))) 3).trans
  unfold actualPalmCutTraceLowWeight
  simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
  repeat first | rw [←ENNReal.ofReal_pow (by positivity)] | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold K0
  nlinarith [hparent,hchild0,hchild,show 0≤2*(7+3*(4608:ℝ)^2) by norm_num]

#print axioms actualPalmConveyorRaiseWeightUniform
end
end ASEPTwoPin
