import ASEPActualPalmCutRaisingPlateauIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPalmCutAdjacentWeight (m:ℕ) (A r s:ℝ):ℝ≥0∞:=
  3*(108*ENNReal.ofReal A+4*(9*actualPalmCutTraceWeight m*(ENNReal.ofReal (r/Real.pi))^2)+
    4*(9*actualPalmCutTraceLowWeight m s))

theorem actualPalmCutAdjacentCutoffBound (m:ℕ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀z,0≤χ1 z∧χ1 z≤1) (hb2:∀z,0≤χ2 z∧χ2 z≤1)
    (M1 M2 γ c C R r s:ℝ) (hM1:0≤M1) (hM2:0≤M2) (hR:1≤R)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hr:C*actualVacancyCutoffDelta γ c (m+1)≤r) (hs:C*actualVacancyCutoffDelta γ c (m+2)≤s)
    (hr0:0<r) (hr1:r≤1) (hs0:0<s) (hs1:s≤1)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+2→v B=0)
    (hEu:complexExchangeEnergy (m+1) u≠⊤) (hEv:complexExchangeEnergy (m+2) v≠⊤):
    let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let U:=actualFixedCutoffLp (m+1) (by omega) (p (m+1)) (hp (m+1)) (hb (m+1)) u
    let V:=actualFixedCutoffLp (m+2) (by omega) (p (m+2)) (hp (m+2)) (hb (m+2)) v
    ENNReal.ofReal (‖actualPalmCutRaiseForm j u V-actualPalmCutRaiseForm j U v‖^2)≤
      actualPalmCutAdjacentWeight m (M1+M2) r s*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+2) v:=by
  intro p hp hb U V
  let Eu:=complexExchangeEnergy (m+1) u
  let Ev:=complexExchangeEnergy (m+2) v
  let F:=actualFixedCutoffLp (m+1) (by omega) (p (m+1)) (hp (m+1)) (hb (m+1))
  let G:=actualFixedCutoffLp (m+2) (by omega) (p (m+2)) (hp (m+2)) (hb (m+2))
  let L:=actualFixedBallLp (m+1) (by omega) r
  let M:=actualFixedBallLp (m+2) (by omega) s
  let a:=actualDoubleLogCutoff χ1 χ2 γ 0 R (m+1)
  let b:=actualDoubleLogCutoff χ1 χ2 γ 0 R (m+2)
  let P:=actualPalmCutRaiseForm j
  have ha:‖(a:ℂ)‖≤1:=by
    have H:=actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R (m+1)
    simpa [actualDoubleLogPlateauScalar,a] using H
  have hb':‖(b:ℂ)‖≤1:=by
    have H:=actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R (m+2)
    simpa [actualDoubleLogPlateauScalar,b] using H
  have ha0:0≤a:=by
    unfold a actualDoubleLogCutoff
    exact mul_nonneg (hb1 _).1 (hb2 _).1
  have hb0:0≤b:=by
    unfold b actualDoubleLogCutoff
    exact mul_nonneg (hb1 _).1 (hb2 _).1
  have ha1:a≤1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha0] using ha
  have hb1':b≤1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0] using hb'
  have hd:‖(b:ℂ)-(a:ℂ)‖≤(M1+M2)/(R*(((m+1:ℕ):ℝ)+1)):=by
    rw [norm_sub_rev]
    exact actualCutoffPlateauDifference χ1 χ2 M1 M2 γ R (by linarith) hM1 hM2 hγ.le hγ1 hb1 hb2 hLip1 hLip2 (m+1)
  have hd1:‖(b:ℂ)-(a:ℂ)‖≤1:=by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hmul:‖(b:ℂ)-(a:ℂ)‖*((m+1:ℕ):ℝ)≤M1+M2:=by
    have hd' :=(le_div_iff₀ (by positivity:0<R*(((m+1:ℕ):ℝ)+1))).1 hd
    have hR' : ((m+1:ℕ):ℝ)≤R*(((m+1:ℕ):ℝ)+1):=by nlinarith [mul_nonneg (show 0≤R-1 by linarith) (show 0≤((m+1:ℕ):ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left hR' (norm_nonneg _)).trans hd'
  have hsq:ENNReal.ofReal (‖(b:ℂ)-(a:ℂ)‖^2)*((m+1:ℕ):ℝ≥0∞)≤ENNReal.ofReal (M1+M2):=by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ hmul
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg ((b:ℂ)-(a:ℂ))]) (by positivity)
  have hH:ENNReal.ofReal (‖((b:ℂ)-(a:ℂ))*P u v‖^2)≤(108*ENNReal.ofReal (M1+M2))*Eu*Ev:=by
    rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    have H:=actualPalmCutRaisingBound m j hj u v hV hEu hEv
    change ENNReal.ofReal (‖P u v‖^2)≤(actualPalmCutTraceWeight m*Ev)*(9*Eu) at H
    apply (mul_le_mul_left' H _).trans
    unfold actualPalmCutTraceWeight
    calc
      _=108*(ENNReal.ofReal (‖(b:ℂ)-(a:ℂ)‖^2)*((m+1:ℕ):ℝ≥0∞))*Eu*Ev:=by ring
      _≤_:=by gcongr
  have hFE:complexExchangeEnergy (m+1) (F u)≤Eu:=actualFixedCutoffLpEnergy (m+1) (by omega) _ _ _ u
  have hGE:complexExchangeEnergy (m+2) (G v)≤Ev:=actualFixedCutoffLpEnergy (m+2) (by omega) _ _ _ v
  have hGhom:∀B,B.card≠m+2→G v B=0:=actualFixedCutoffLpHomogeneous _ _ _ _ _ v
  let Kp:=9*actualPalmCutTraceWeight m*(ENNReal.ofReal (r/Real.pi))^2
  let Kc:=9*actualPalmCutTraceLowWeight m s
  have hFL:ENNReal.ofReal (‖P (F (L u)) v‖^2)≤Kp*Eu*Ev:=by
    have he:L (F u)=F (L u):=actualFixedCutoffBallCommute (m+1) (by omega) r (p (m+1)) (hp (m+1)) (hb (m+1)) u
    rw [←he]
    apply (actualPalmCutRaisingLowParentBound m j hj r hr0 hr1 (F u) v hV (ne_top_of_le_ne_top hEu hFE) hEv).trans
    calc
      _≤(actualPalmCutTraceWeight m*Ev)*(9*((ENNReal.ofReal (r/Real.pi))^2*Eu)):=by gcongr
      _=_:=by unfold Kp;ring
  have hL:ENNReal.ofReal (‖P (L u) v‖^2)≤Kp*Eu*Ev:=
    (actualPalmCutRaisingLowParentBound m j hj r hr0 hr1 u v hV hEu hEv).trans_eq (by unfold Kp;ring)
  have hGM:ENNReal.ofReal (‖P u (G (M v))‖^2)≤Kc*Eu*Ev:=by
    have he:M (G v)=G (M v):=actualFixedCutoffBallCommute (m+2) (by omega) s (p (m+2)) (hp (m+2)) (hb (m+2)) v
    rw [←he]
    apply (actualPalmCutRaisingLowChildBound m j hj s hs0 hs1 u (G v) hEu (ne_top_of_le_ne_top hEv hGE)).trans
    calc
      _≤(actualPalmCutTraceLowWeight m s*Ev)*(9*Eu):=by gcongr
      _=_:=by unfold Kc;ring
  have hM:ENNReal.ofReal (‖P u (M v)‖^2)≤Kc*Eu*Ev:=
    (actualPalmCutRaisingLowChildBound m j hj s hs0 hs1 u v hEu hEv).trans_eq (by unfold Kc;ring)
  have htwo (x y:ℂ) (d:ℝ) (hd:‖(d:ℂ)‖≤1) (K:ℝ≥0∞) (hx:ENNReal.ofReal (‖x‖^2)≤K) (hy:ENNReal.ofReal (‖y‖^2)≤K):
      ENNReal.ofReal (‖x-(d:ℂ)*y‖^2)≤4*K:=by
    have hdy:‖(d:ℂ)*y‖≤‖y‖:=by rw [norm_mul];simpa using mul_le_mul_of_nonneg_right hd (norm_nonneg y)
    have hnorm:= (norm_sub_le x ((d:ℂ)*y)).trans (add_le_add_left hdy _)
    have hsq:= (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
    have H:‖x-(d:ℂ)*y‖^2≤2*(‖x‖^2+‖y‖^2):=hsq.trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
    apply (ENNReal.ofReal_le_ofReal H).trans
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (mul_le_mul_left' (add_le_add hx hy) 2).trans_eq (by ring)
  have h1:=htwo (P (F (L u)) v) (P (L u) v) a ha (Kp*Eu*Ev) hFL hL
  have h2:=htwo (P u (G (M v))) (P u (M v)) b hb' (Kc*Eu*Ev) hGM hM
  have he1:F u-(a:ℂ) • u=F (L u)-(a:ℂ) • (L u):=
    actualPalmCutPlateauRemainderEq (m+1) (by omega) χ1 χ2 hm1 hm2 hb1 hb2 γ c C R r hc hC hr u hU
  have he2:G v-(b:ℂ) • v=G (M v)-(b:ℂ) • (M v):=
    actualPalmCutPlateauRemainderEq (m+2) (by omega) χ1 χ2 hm1 hm2 hb1 hb2 γ c C R s hc hC hs v hV
  change ENNReal.ofReal (‖P u (G v)-P (F u) v‖^2)≤_
  rw [actualPalmCutAdjacentPlateauIdentity j u v (F u) (G v) a b,he1,he2,actualPalmCutRaiseFormSubLeft,actualPalmCutRaiseFormSubRight,actualPalmCutRaiseFormScaleLeft,actualPalmCutRaiseFormScaleRight]
  let X:=((b:ℂ)-(a:ℂ))*P u v
  let Y:=P u (G (M v))-(b:ℂ)*P u (M v)
  let Z:=P (F (L u)) v-(a:ℂ)*P (L u) v
  change ENNReal.ofReal (‖X+Y-Z‖^2)≤_
  have hnorm:= (norm_sub_le (X+Y) Z).trans (add_le_add_right (norm_add_le X Y) _)
  have hsq:= (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  have H:‖X+Y-Z‖^2≤3*(‖X‖^2+‖Y‖^2+‖Z‖^2):=hsq.trans (by nlinarith [sq_nonneg (‖X‖-‖Y‖),sq_nonneg (‖X‖-‖Z‖),sq_nonneg (‖Y‖-‖Z‖)])
  apply (ENNReal.ofReal_le_ofReal H).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (by positivity) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply (mul_le_mul_left' (add_le_add (add_le_add hH h2) h1) 3).trans_eq
  unfold actualPalmCutAdjacentWeight Kp Kc Eu Ev
  ring

#print axioms actualPalmCutAdjacentCutoffBound
end
end ASEPTwoPin
