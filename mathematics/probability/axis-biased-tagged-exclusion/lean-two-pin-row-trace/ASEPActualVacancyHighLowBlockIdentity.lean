import ASEPActualVacancyLowProjectionLinear
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCutoffHighTaggedScalar (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C)
    (j:TaggedShiftKind) (r:ℕ→ℝ) (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀n B,B.card≠n→u n B=0) (n:ℕ):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let H:=actualHighTaggedOutput r j u hu n
    let hH:=actualHighTaggedOutput_l2 r j u hu n
    actualDegreeBoundedCutoff n p hp hb H hH=
      (fun B=>actualDoubleLogPlateauScalar χ1 χ2 γ R n*H B):=by
  intro p hp hb H hH
  by_cases hn:0<n
  · unfold actualDegreeBoundedCutoff actualDoubleLogPlateauScalar
    rw [dif_pos hn,if_neg hn.ne']
    exact actualCutoffHighScalarIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn (r n) (hr n)
      (actualTaggedDifference j (u n)) (actualTaggedDifference_l2 j _ (hu n)) (actualTaggedDifference_card j n (u n) (hcard n))
  · have h:n=0:=by omega
    unfold actualDegreeBoundedCutoff actualDoubleLogPlateauScalar
    rw [dif_neg hn,if_pos h]
    funext B
    rw [one_mul]

theorem actualVacancyCenteredBlockDegreeScalar (b:VacancyCenteredKind) (a:Site) (s:ℕ→ℂ)
    (V:ℕ→Finset Site→ℂ) (n:ℕ):
    actualVacancyCenteredBlock b a (fun m B=>s m*V m B) n=
      (fun B=>s (actualVacancyCenteredSourceDegree b n)*actualVacancyCenteredBlock b a V n B):=by
  funext B
  cases b
  · unfold actualVacancyCenteredBlock actualVacancyCenteredSourceDegree
    by_cases hn:n=0
    · simp [hn]
    · simp [hn,actualPinCreation]
  · unfold actualVacancyCenteredBlock actualVacancyCenteredSourceDegree
    simp [actualPinCreation,pinSlice]
  · unfold actualVacancyCenteredBlock actualVacancyCenteredSourceDegree
    simp [pinSlice]

theorem actualVacancyHighLowBlockIdentity (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C)
    (j:TaggedShiftKind) (r:ℕ→ℝ) (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀n B,B.card≠n→u n B=0)
    (b:VacancyCenteredKind) (a:Site) (n:ℕ):
    let p:=fun m=>actualCutoffTorusSymbol χ1 χ2 γ c C R m
    let hp:=fun m=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R m
    let hb:=fun m=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R m
    let H:=actualHighTaggedOutput r j u hu
    let hH:=actualHighTaggedOutput_l2 r j u hu
    let FH:=fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (H m) (hH m)
    let hFH:=fun m=>actualDegreeBoundedCutoffL2 m (p m) (hp m) (hb m) (H m) (hH m)
    let MH:=actualVacancyCenteredBlock b a H n
    let hMH:=actualVacancyCenteredBlock_l2 b a H hH n
    let MFH:=actualVacancyCenteredBlock b a FH n
    let hMFH:=actualVacancyCenteredBlock_l2 b a FH hFH n
    let FMH:=actualDegreeBoundedCutoff n (p n) (hp n) (hb n) MH hMH
    let hFMH:=actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) MH hMH
    let L:=actualVacancyLowCenteredHigh b a r j u hu n
    let hL:=actualVacancyLowCenteredHigh_l2 b a r j u hu n
    actualLowOutputBlock n (r n) (fun B=>MFH B-FMH B) (actualL2_sub _ _ hMFH hFMH)=
      (fun B=>actualDoubleLogPlateauScalar χ1 χ2 γ R (actualVacancyCenteredSourceDegree b n)*L B-
        actualDegreeBoundedCutoff n (p n) (hp n) (hb n) L hL B):=by
  intro p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH L hL
  let s:=actualDoubleLogPlateauScalar χ1 χ2 γ R
  have hFHs:FH=(fun m B=>s m*H m B):=by
    funext m
    exact actualCutoffHighTaggedScalar χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC j r hr u hu hcard m
  have hMFHs:MFH=(fun B=>s (actualVacancyCenteredSourceDegree b n)*MH B):=by
    unfold MFH MH
    rw [hFHs]
    exact actualVacancyCenteredBlockDegreeScalar b a s H n
  rw [actualLowOutputBlock_sub n (r n) MFH FMH hMFH hFMH]
  have he:∀(f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),f=g→actualLowOutputBlock n (r n) f hf=actualLowOutputBlock n (r n) g hg:=by intro f g hf hg h;subst g;rfl
  rw [he MFH _ hMFH (actualL2_scale (s (actualVacancyCenteredSourceDegree b n)) _ hMH) hMFHs,actualLowOutputBlock_scale n (r n) (s (actualVacancyCenteredSourceDegree b n)) MH hMH]
  have hf:actualLowOutputBlock n (r n) FMH hFMH=actualDegreeBoundedCutoff n (p n) (hp n) (hb n) L hL:=
    actualLowOutputBlockBoundedCommute n (r n) (p n) (hp n) (hb n) MH hMH
  rw [hf]
  rfl

#print axioms actualCutoffHighTaggedScalar
#print axioms actualVacancyHighLowBlockIdentity
end
end ASEPTwoPin
