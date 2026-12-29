import ASEPActualPalmCutRaisingContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmCutRaiseFormSubLeft (j:TaggedShiftKind) (u v w:GlobalCloudL2):
    actualPalmCutRaiseForm j (u-v) w=actualPalmCutRaiseForm j u w-actualPalmCutRaiseForm j v w:=by
  simp only [actualPalmCutRaiseFormInner,map_sub,inner_sub_right]

theorem actualPalmCutRaiseFormSubRight (j:TaggedShiftKind) (u v w:GlobalCloudL2):
    actualPalmCutRaiseForm j u (v-w)=actualPalmCutRaiseForm j u v-actualPalmCutRaiseForm j u w:=by
  simp only [actualPalmCutRaiseFormInner,inner_sub_left]

theorem actualPalmCutRaiseFormScaleLeft (j:TaggedShiftKind) (c:ℝ) (u v:GlobalCloudL2):
    actualPalmCutRaiseForm j ((c:ℂ) • u) v=(c:ℂ)*actualPalmCutRaiseForm j u v:=by
  simp only [actualPalmCutRaiseFormInner,map_smul,inner_smul_right,smul_eq_mul]

theorem actualPalmCutRaiseFormScaleRight (j:TaggedShiftKind) (c:ℝ) (u v:GlobalCloudL2):
    actualPalmCutRaiseForm j u ((c:ℂ) • v)=(c:ℂ)*actualPalmCutRaiseForm j u v:=by
  simp only [actualPalmCutRaiseFormInner,inner_smul_left,Complex.star_def,Complex.conj_ofReal]

theorem actualPalmCutAdjacentPlateauIdentity (j:TaggedShiftKind) (u v U V:GlobalCloudL2) (s t:ℝ):
    actualPalmCutRaiseForm j u V-actualPalmCutRaiseForm j U v=
      ((t:ℂ)-(s:ℂ))*actualPalmCutRaiseForm j u v+
        actualPalmCutRaiseForm j u (V-(t:ℂ) • v)-actualPalmCutRaiseForm j (U-(s:ℂ) • u) v:=by
  rw [actualPalmCutRaiseFormSubRight,actualPalmCutRaiseFormSubLeft,actualPalmCutRaiseFormScaleLeft,actualPalmCutRaiseFormScaleRight]
  ring

theorem actualPalmCutPlateauRemainderEq (n:ℕ) (hn:0<n) (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R r:ℝ) (hc:0<c) (hC:0<C)
    (hr:C*actualVacancyCutoffDelta γ c n≤r)
    (g:GlobalCloudL2) (hG:∀B,B.card≠n→g B=0):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let F:=actualFixedCutoffLp n hn p hp hb
    let L:=actualFixedBallLp n hn r
    let s:=actualDoubleLogCutoff χ1 χ2 γ 0 R n
    F g-(s:ℂ) • g=F (L g)-(s:ℂ) • (L g):=by
  intro p hp hb F L s
  apply lp.ext;funext B
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have h:=actualCutoffMinusPlateauLow χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r hr g hg hG
  have hs:actualDoubleLogPlateauScalar χ1 χ2 γ R n=(s:ℂ):=by simp [actualDoubleLogPlateauScalar,s,Nat.ne_of_gt hn]
  rw [hs] at h
  exact congrFun h B

#print axioms actualPalmCutAdjacentPlateauIdentity
#print axioms actualPalmCutPlateauRemainderEq
end
end ASEPTwoPin
