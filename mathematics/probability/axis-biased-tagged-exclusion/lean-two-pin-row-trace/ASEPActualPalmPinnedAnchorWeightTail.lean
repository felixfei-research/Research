import ASEPActualPalmPinnedAnchorPlateauBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualAnchorCutoffTailLogs (γ c C:ℝ) (_hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (m:ℕ) (r:ℝ) (hr:r=C*actualVacancyCutoffDelta γ c (m+2)) (hr1:r≤1):
    let x:ℝ:=(m:ℝ)+3
    let A:=3+2*|Real.log C|+2*c
    0≤Real.log (2+((m+2:ℕ):ℝ)/r^2) ∧
      Real.log (2+((m+2:ℕ):ℝ)/r^2)≤A*x ∧
      0≤Real.log (2+((m+2:ℕ):ℝ)/r) ∧
      Real.log (2+((m+2:ℕ):ℝ)/r)≤A*x ∧
      0≤Real.log (2+((m+2:ℕ):ℝ)) ∧
      Real.log (2+((m+2:ℕ):ℝ))≤A*x:=by
  intro x A
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hx0:0<x:=lt_of_lt_of_le (by norm_num) hx
  have hr0:0<r:=by rw [hr];exact mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hlogr:Real.log r=Real.log C-c*x^γ:=by
    rw [hr,actualVacancyCutoffDelta,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp]
    push_cast;unfold x;ring_nf
  have hL: -Real.log r≤|Real.log C|+c*x:=by
    rw [hlogr]
    have hp:x^γ≤x:=by simpa using Real.rpow_le_rpow_of_exponent_le hx hγ1
    linarith [neg_abs_le (Real.log C),mul_le_mul_of_nonneg_left hp hc.le]
  have hm:((m+2:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have hq:2+((m+2:ℕ):ℝ)/r^2≤3*x/r^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hr0)).2
    have h:(2+((m+2:ℕ):ℝ)/r^2)*r^2=2*r^2+((m+2:ℕ):ℝ):=by field_simp
    rw [h]
    nlinarith [show r^2≤1 by nlinarith]
  have hbig:=Real.log_le_log (by positivity:0<2+((m+2:ℕ):ℝ)/r^2) hq
  rw [Real.log_div (by positivity:3*x≠0) (sq_pos_of_pos hr0).ne', Real.log_pow] at hbig
  have h3:Real.log (3*x)≤3*x:=by linarith [Real.log_le_sub_one_of_pos (by positivity:0<3*x)]
  have hAA:Real.log (2+((m+2:ℕ):ℝ)/r^2)≤A*x:=by
    unfold A
    nlinarith [mul_nonneg (abs_nonneg (Real.log C)) (show 0≤x-1 by linarith)]
  have hmono1:Real.log (2+((m+2:ℕ):ℝ)/r)≤Real.log (2+((m+2:ℕ):ℝ)/r^2):=by
    apply Real.log_le_log (by positivity)
    gcongr
    nlinarith
  have hmono2:Real.log (2+((m+2:ℕ):ℝ))≤Real.log (2+((m+2:ℕ):ℝ)/r):=by
    apply Real.log_le_log (by positivity)
    gcongr
    exact (le_div_iff₀ hr0).2 (by nlinarith)
  refine ⟨?_,hAA,?_,hmono1.trans hAA,?_,hmono2.trans (hmono1.trans hAA)⟩ <;>
    apply Real.log_nonneg <;> linarith [show 0≤((m+2:ℕ):ℝ)/r^2 by positivity,show 0≤((m+2:ℕ):ℝ)/r by positivity,show 0≤((m+2:ℕ):ℝ) by positivity]

theorem actualPinnedAnchorWeightReal (ρ:ℝ) (m:ℕ) (r:ℝ) (hr:0<r):
    actualPinnedAnchorWeight ρ m r=ENNReal.ofReal (
      ‖2*(ρ:ℂ)-1‖^2*
      (32*(((m+2:ℕ):ℝ)*8320*r*(Real.log (2+((m+2:ℕ):ℝ)/r^2))^2*(36000*((m+2:ℕ):ℝ)))*
        (((m+2:ℕ):ℝ)*33280*(Real.log (2+((m+2:ℕ):ℝ)))^2*(36000*((m+2:ℕ):ℝ)))+
       8*((m+1:ℕ):ℝ)*(2*(r/Real.pi)+16*(((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)*15*r*
         Real.log (2+((m+2:ℕ):ℝ)/r)*(36000*((m+2:ℕ):ℝ))))*(8*((m+1:ℕ):ℝ)))):=by
  unfold actualPinnedAnchorWeight actualAnchorHalfLowWeight actualAnchorHalfHighWeight actualAnchorIncidentWeight
  have hlog:0≤Real.log (2+((m+2:ℕ):ℝ)/r):=by apply Real.log_nonneg;linarith [show 0≤((m+2:ℕ):ℝ)/r by positivity]
  simp only [←ENNReal.ofReal_natCast,←ENNReal.ofReal_ofNat]
  repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

#print axioms actualAnchorCutoffTailLogs
theorem actualPinnedAnchorWeightUniform (ρ γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃ K:ℝ≥0∞,K≠⊤∧∀m:ℕ, let r:=C*actualVacancyCutoffDelta γ c (m+2)
      r≤1→actualPinnedAnchorWeight ρ m r≤K:=by
  obtain ⟨M,hM,hpoly⟩:=actualCutoffPolynomialAbsorbed 8 γ c hγ hc
  let A:=3+2*|Real.log C|+2*c
  let Q:=‖2*(ρ:ℂ)-1‖^2*(32*8320*36000*33280*36000*A^4+64*(2+16*15*36000*A))
  refine ⟨ENNReal.ofReal (Q*C*M),ENNReal.ofReal_ne_top,?_⟩
  intro m r hr1
  let x:ℝ:=(m:ℝ)+3
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hA:0≤A:=by unfold A;positivity
  have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  obtain ⟨hlo0,hlo,hi0,hi,hh0,hh⟩:=actualAnchorCutoffTailLogs γ c C hγ hγ1 hc hC m r rfl hr1
  have hn1:((m+1:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have hn2:((m+2:ℕ):ℝ)≤x:=by push_cast;unfold x;linarith
  have hratio:r/Real.pi≤r:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
  rw [actualPinnedAnchorWeightReal ρ m r hr0]
  apply ENNReal.ofReal_le_ofReal
  have hl:((m+2:ℕ):ℝ)*8320*r*(Real.log (2+((m+2:ℕ):ℝ)/r^2))^2*(36000*((m+2:ℕ):ℝ))≤
      x*8320*r*(A*x)^2*(36000*x):=by gcongr
  have hhigh:((m+2:ℕ):ℝ)*33280*(Real.log (2+((m+2:ℕ):ℝ)))^2*(36000*((m+2:ℕ):ℝ))≤
      x*33280*(A*x)^2*(36000*x):=by gcongr
  have hinc:((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)*15*r*Real.log (2+((m+2:ℕ):ℝ)/r)*(36000*((m+2:ℕ):ℝ))≤
      x*x*15*r*(A*x)*(36000*x):=by gcongr
  have hx8:x^8*r≤C*M:=by
    have hp:=hpoly (m+2)
    push_cast at hp
    rw [show (m:ℝ)+2+1=x by unfold x;ring] at hp
    have hdel:actualVacancyCutoffDelta γ c (m+2)=Real.exp (-c*x^γ):=by unfold actualVacancyCutoffDelta;push_cast;rw [show (m:ℝ)+2+1=x by unfold x;ring]
    rw [←hdel] at hp
    change x^(8:ℝ)*actualVacancyCutoffDelta γ c (m+2)≤M/x^2 at hp
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hp
    have hp':x^8*actualVacancyCutoffDelta γ c (m+2)≤M:=hp.trans
      ((div_le_iff₀ (sq_pos_of_pos hx0)).2 (by nlinarith [mul_nonneg hM.le (show 0≤x^2-1 by nlinarith)]))
    change x^8*(C*actualVacancyCutoffDelta γ c (m+2))≤_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp' hC.le
  have h2:x^2≤x^8:=by exact pow_le_pow_right₀ hx (by norm_num)
  have h6:x^6≤x^8:=by exact pow_le_pow_right₀ hx (by norm_num)
  calc
    _≤ ‖2*(ρ:ℂ)-1‖^2*
      (32*(x*8320*r*(A*x)^2*(36000*x))*(x*33280*(A*x)^2*(36000*x))+
       8*x*(2*r+16*(x*x*15*r*(A*x)*(36000*x)))*(8*x)):=by gcongr
    _= ‖2*(ρ:ℂ)-1‖^2*
      ((32*8320*36000*33280*36000*A^4)*(x^8*r)+128*(x^2*r)+
       (64*16*15*36000*A)*(x^6*r)):=by ring
    _≤Q*(x^8*r):=by
      unfold Q
      calc
        _≤ ‖2*(ρ:ℂ)-1‖^2*
          ((32*8320*36000*33280*36000*A^4)*(x^8*r)+128*(x^8*r)+
           (64*16*15*36000*A)*(x^8*r)):=by gcongr
        _=_:=by ring
    _≤Q*(C*M):=mul_le_mul_of_nonneg_left hx8 (by unfold Q;positivity)
    _=Q*C*M:=by ring

#print axioms actualPinnedAnchorWeightReal
#print axioms actualPinnedAnchorWeightUniform
end
end ASEPTwoPin
