import ASEPActualVacancyLowInputUniformBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1600000

theorem actualVacancyFullCommutatorUniformBound (χ1 χ2:ℝ→ℝ)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
      (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
      (R:ℝ) (hR:1≤R),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let V:=fun n=>actualTaggedDifference j (u n)
      let hV:=fun n=>actualTaggedDifference_l2 j (u n) (hu n)
      (∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV p hp hb n))≤
        K*((∑'n,complexExchangeEnergy n (u n))+∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)):=by
  obtain ⟨K,hK,hKb⟩:=actualVacancyHighLowUniformBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail hhigh
  obtain ⟨L,hL,hLb⟩:=actualVacancyLowInputUniformBound γ c C ρ hγ hγ1 hc hC hρ0 hρ j a r hr hrtail
  let D:=256*ENNReal.ofReal ((M1+M2)^2)
  have hD:D≠⊤:=by unfold D;finiteness
  refine ⟨2*(2*(K+D)+L),by finiteness,?_⟩
  intro u hu hcard hE hW R hR p hp hb V hV
  let E:=∑'n,complexExchangeEnergy n (u n)
  let W:=∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
  let H:=actualHighTaggedOutput r j u hu
  let hH:=actualHighTaggedOutput_l2 r j u hu
  let Lo:=actualLowTaggedDegree r j u hu
  let hLo:=actualLowTaggedDegree_l2 r j u hu
  let FH:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (H n) (hH n)
  let hFH:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (H n) (hH n)
  let MH:=fun n=>actualVacancyDegreeOutput ρ a H n
  let hMH:=fun n=>actualVacancyDegreeOutput_l2 ρ a H hH n
  let MFH:=fun n=>actualVacancyDegreeOutput ρ a FH n
  let hMFH:=fun n=>actualVacancyDegreeOutput_l2 ρ a FH hFH n
  let FMH:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (MH n) (hMH n)
  let hFMH:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (MH n) (hMH n)
  let Q:=fun n X=>MFH n X-FMH n X
  let hQ:=fun n=>actualL2_sub _ _ (hMFH n) (hFMH n)
  let Low:=fun n=>actualLowOutputBlock n (r n) (Q n) (hQ n)
  let Hi:=fun n=>actualHighDegreeOutput n (r n) (Q n) (hQ n)
  have hLow:(∑'n,homogeneousSqMass n (Low n))≤K*(E+W):=hKb u hu hcard hE R
  have hHi:(∑'n,homogeneousSqMass n (Hi n))≤D*(E+W):=by
    have hh:=actualVacancyDoubleLogHighHighBound χ1 χ2 M1 M2 γ R ρ (by linarith) hM1 hM2 hγ.le hγ1 hρ0 hρ.le hb1 hb2 hLip1 hLip2 r j a u hu
    dsimp only at hh
    have hHi':(∑'n,homogeneousSqMass n (Hi n))≤256*ENNReal.ofReal (((M1+M2)/R)^2)*E:=by
      apply le_trans _ hh
      apply le_of_eq
      apply tsum_congr
      intro n
      unfold Hi Q
      rw [actualVacancyFullHighCommutatorIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C R ρ hc hC j r hhigh u hu hcard a n]
    apply hHi'.trans
    have hs:(M1+M2)/R≤M1+M2:=div_le_self (by positivity) hR
    have hsq:((M1+M2)/R)^2≤(M1+M2)^2:=(sq_le_sq₀ (by positivity) (by positivity)).2 hs
    exact mul_le_mul' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hsq) 256) (le_add_of_nonneg_right (zero_le _))
  have hQbound:(∑'n,homogeneousSqMass n (Q n))≤2*(K+D)*(E+W):=by
    have hsplit:∀n,homogeneousSqMass n (Q n)≤2*(homogeneousSqMass n (Low n)+homogeneousSqMass n (Hi n)):=by
      intro n
      have he:Q n=(fun B=>Low n B+Hi n B):=by
        unfold Hi
        rw [actualHighDegreeOutput_eq_subLow]
        funext B
        unfold Low
        ring
      rw [he]
      exact homogeneousSqMass_add n _ _
    have hh:=ENNReal.tsum_le_tsum hsplit
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_add] at hh
    exact hh.trans ((mul_le_mul_left' (add_le_add hLow hHi) 2).trans_eq (by ring))
  have hLoBound:(∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a Lo hLo p hp hb n))≤L*(E+W):=
    hLb u hu hcard hE hW p hp hb
  have hHsub:H=(fun m B=>V m B-Lo m B):=by
    funext m;exact actualHighTaggedDegree_sub r j u hu hcard m
  have hsplit:∀n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV p hp hb n)≤
      2*(homogeneousSqMass n (Q n)+homogeneousSqMass n (actualDegreeVacancyCommutator ρ a Lo hLo p hp hb n)):=by
    intro n
    have hsub:=actualDegreeVacancyCommutator_sub ρ a V Lo hV hLo p hp hb n
    have hcongr:actualDegreeVacancyCommutator ρ a H hH p hp hb n=
      actualDegreeVacancyCommutator ρ a (fun m B=>V m B-Lo m B) (fun m=>actualL2_sub _ _ (hV m) (hLo m)) p hp hb n:=by congr 1
    rw [←hcongr] at hsub
    have he:actualDegreeVacancyCommutator ρ a V hV p hp hb n=
      (fun B=>Q n B+actualDegreeVacancyCommutator ρ a Lo hLo p hp hb n B):=by
      funext B
      have hh:=congrFun hsub B
      change Q n B=actualDegreeVacancyCommutator ρ a V hV p hp hb n B-actualDegreeVacancyCommutator ρ a Lo hLo p hp hb n B at hh
      linear_combination -hh
    rw [he]
    exact homogeneousSqMass_add n _ _
  have hh:=ENNReal.tsum_le_tsum hsplit
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add] at hh
  exact hh.trans ((mul_le_mul_left' (add_le_add hQbound hLoBound) 2).trans_eq (by ring))

#print axioms actualVacancyFullCommutatorUniformBound
end
end ASEPTwoPin
