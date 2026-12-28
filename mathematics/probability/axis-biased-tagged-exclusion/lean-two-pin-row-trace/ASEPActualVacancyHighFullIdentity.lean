import ASEPActualCutoffHighCommutation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualHighTaggedOutput_card (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀n B,B.card≠n→u n B=0) (n:ℕ) (B:Finset Site) (h:B.card≠n):
    actualHighTaggedOutput r j u hu n B=0:=by
  unfold actualHighTaggedOutput actualHighDegreeOutput
  split_ifs with hn
  · dsimp only
    rw [actualTaggedDifference_card j n _ (hcard n) B h,actualPhysicalBallProjection_homogeneous n hn _ _ _ B h,sub_self]
  · rfl

theorem actualVacancyDegreeOutput_card (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ)
    (hcard:∀n B,B.card≠n→V n B=0) (n:ℕ) (hn:0<n) (B:Finset Site) (h:B.card≠n):
    actualVacancyDegreeOutput ρ a V n B=0:=by
  unfold actualVacancyDegreeOutput
  rw [hcard n B h,actualNumberProjection]
  have hR:actualPinCreation a (V (n-1)) B=0:=by
    unfold actualPinCreation
    split_ifs with ha
    · apply hcard
      have hh:=Finset.card_erase_add_one ha
      omega
    · rfl
  have hL:pinSlice a (V (n+1)) B=0:=by exact pinSlice_card n (V (n+1)) a (hcard (n+1)) B h
  rw [hR,hL]
  split_ifs <;> simp [hcard n B h]

theorem actualVacancyFullHighCommutatorIdentity (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R ρ:ℝ) (hc:0<c) (hC:0<C)
    (j:TaggedShiftKind) (r:ℕ→ℝ) (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀n B,B.card≠n→u n B=0)
    (a:Site) (n:ℕ):
    let p:=fun m=>actualCutoffTorusSymbol χ1 χ2 γ c C R m
    let hp:=fun m=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R m
    let hb:=fun m=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R m
    let s:=fun m=>(actualDoubleLogCutoff χ1 χ2 γ 0 R m:ℂ)
    let H:=actualHighTaggedOutput r j u hu
    let hH:=actualHighTaggedOutput_l2 r j u hu
    let FH:=fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (H m) (hH m)
    let hFH:=fun m=>actualDegreeBoundedCutoffL2 m (p m) (hp m) (hb m) (H m) (hH m)
    let MH:=actualVacancyDegreeOutput ρ a H n
    let hMH:=actualVacancyDegreeOutput_l2 ρ a H hH n
    let MFH:=actualVacancyDegreeOutput ρ a FH n
    let hMFH:=actualVacancyDegreeOutput_l2 ρ a FH hFH n
    let FMH:=actualDegreeBoundedCutoff n (p n) (hp n) (hb n) MH hMH
    let hFMH:=actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) MH hMH
    actualHighDegreeOutput n (r n) (fun B=>MFH B-FMH B) (actualL2_sub _ _ hMFH hFMH)=
      actualHighDegreeOutput n (r n) (actualVacancyHighScalarCommutator ρ a s H n)
        (actualVacancyHighScalarCommutator_l2 ρ a s H hH n):=by
  intro p hp hb s H hH FH hFH MH hMH MFH hMFH FMH hFMH
  have hFHs:FH=(fun m B=>s m*H m B):=by
    funext m
    by_cases hm:0<m
    · have hh:=actualCutoffHighTaggedScalar χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC j r hr u hu hcard m
      simpa [FH,s,actualDoubleLogPlateauScalar,hm.ne'] using hh
    · have hz:m=0:=by omega
      subst m
      unfold FH H actualHighTaggedOutput actualHighDegreeOutput actualDegreeBoundedCutoff
      simp
      rfl
  have hMFHs:MFH=actualVacancyDegreeOutput ρ a (fun m B=>s m*H m B) n:=by unfold MFH;rw [hFHs]
  by_cases hn:0<n
  · have hMHcard:∀B,B.card≠n→MH B=0:=actualVacancyDegreeOutput_card ρ a H (fun m B h=>actualHighTaggedOutput_card r j u hu hcard m B h) n hn
    have he:actualHighDegreeOutput n (r n) FMH hFMH=
        (fun B=>s n*actualHighDegreeOutput n (r n) MH hMH B):=by
      unfold FMH
      rw [actualHighDegreeBoundedCommutation]
      unfold actualDegreeBoundedCutoff
      rw [dif_pos hn]
      exact actualCutoffHighScalarIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn (r n) (hr n) MH hMH hMHcard
    have hh:∀(f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),
      actualHighDegreeOutput n (r n) (fun B=>f B-g B) (actualL2_sub f g hf hg)=
        (fun B=>actualHighDegreeOutput n (r n) f hf B-actualHighDegreeOutput n (r n) g hg B):=by
      intro f g hf hg
      rw [actualHighDegreeOutput_eq_subLow,actualLowOutputBlock_sub n (r n) f g hf hg,actualHighDegreeOutput_eq_subLow,actualHighDegreeOutput_eq_subLow]
      funext B;ring
    rw [hh MFH FMH hMFH hFMH,he]
    have ho:∀(f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),f=g→actualHighDegreeOutput n (r n) f hf=actualHighDegreeOutput n (r n) g hg:=by intro f g hf hg h;subst g;rfl
    rw [ho MFH _ hMFH (actualVacancyDegreeOutput_l2 ρ a _ (fun m=>actualL2_scale (s m) _ (hH m)) n) hMFHs]
    unfold actualVacancyHighScalarCommutator
    rw [hh (actualVacancyDegreeOutput ρ a (fun m B=>s m*H m B) n) (fun B=>s n*MH B) (actualVacancyDegreeOutput_l2 ρ a _ (fun m=>actualL2_scale (s m) _ (hH m)) n) (actualL2_scale (s n) MH hMH)]
    have hscale:actualHighDegreeOutput n (r n) (fun B=>s n*MH B) (actualL2_scale (s n) MH hMH)=(fun B=>s n*actualHighDegreeOutput n (r n) MH hMH B):=by
      rw [actualHighDegreeOutput_eq_subLow n (r n) (fun B=>s n*MH B) (actualL2_scale (s n) MH hMH),actualLowOutputBlock_scale n (r n) (s n) MH hMH,actualHighDegreeOutput_eq_subLow n (r n) MH hMH]
      funext B;ring
    rw [hscale]
  · unfold actualHighDegreeOutput
    rw [dif_neg hn,dif_neg hn]

#print axioms actualVacancyDegreeOutput_card
#print axioms actualVacancyFullHighCommutatorIdentity
end
end ASEPTwoPin
