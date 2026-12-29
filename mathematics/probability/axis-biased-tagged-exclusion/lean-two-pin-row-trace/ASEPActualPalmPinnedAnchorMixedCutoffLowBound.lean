import ASEPActualPalmNonStripCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPhysicalPinnedAnchorMixedCutoffLowBound (ρ:ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C R:ℝ) (hc:0<c) (hC:0<C) (m:ℕ) (r:ℝ)
    (hr:C*actualVacancyCutoffDelta γ c (m+2)≤r) (hr0:0<r) (hr1:r≤1)
    (g v:GlobalCloudL2) (hG:∀B,B.card≠m+2→g B=0) (hV:∀B,B.card≠m+2→v B=0) (hE:complexExchangeEnergy (m+2) g≠⊤) (hEv:complexExchangeEnergy (m+2) v≠⊤):
    let n:=m+2
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    let s:=actualDoubleLogCutoff χ1 χ2 γ 0 R n

    ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j (actualFixedCutoffLp n (by omega) p hp hb g-(s:ℂ) • g) v‖^2)≤
      4*actualPinnedAnchorWeight ρ m r*complexExchangeEnergy n g*complexExchangeEnergy n v:=by
  intro n p hp hb s
  let F:=actualFixedCutoffLp n (by omega) p hp hb
  let L:=actualFixedBallLp n (by omega) r g
  let H:=F g-(s:ℂ) • g
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have he: H=F L-(s:ℂ) • L:=by
    apply lp.ext;funext B
    have h:=actualCutoffMinusPlateauLow χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n (by omega) r hr g hg hG
    have hs:actualDoubleLogPlateauScalar χ1 χ2 γ R n=(s:ℂ):=by simp [actualDoubleLogPlateauScalar,s,n]
    rw [hs] at h
    change actualPhysicalBoundedMultiplier n (by omega) p hp hb g hg B-(s:ℂ)*g B=
      actualPhysicalBoundedMultiplier n (by omega) p hp hb (actualPhysicalBallProjection n (by omega) r g hg) _ B-
        (s:ℂ)*actualPhysicalBallProjection n (by omega) r g hg B
    exact congrFun h B
  have hscalar:‖(s:ℂ)‖≤1:=by
    have hs:actualDoubleLogPlateauScalar χ1 χ2 γ R n=(s:ℂ):=by simp [actualDoubleLogPlateauScalar,s,n]
    rw [←hs];exact actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R n
  have hFG:∀B,B.card≠n→F g B=0:=actualFixedCutoffLpHomogeneous n (by omega) p hp hb g
  have hFE:complexExchangeEnergy n (F g)≤complexExchangeEnergy n g:=actualFixedCutoffLpEnergy n (by omega) p hp hb g
  let K:=actualPinnedAnchorWeight ρ m r*complexExchangeEnergy n g*complexExchangeEnergy n v
  have hFL:ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j (F L) v‖^2)≤K:=by
    have heq:=actualFixedCutoffBallCommute n (by omega) r p hp hb g
    change actualFixedBallLp n (by omega) r (F g)=F L at heq
    rw [←heq]
    exact (actualPhysicalPinnedAnchorFormLowInput ρ j hj m r hr0 hr1 (F g) v hFG hV (ne_top_of_le_ne_top hE hFE) hEv).trans
      (mul_le_mul_right' (mul_le_mul_left' hFE _) _)
  have hL:ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j L v‖^2)≤K:=
    actualPhysicalPinnedAnchorFormLowInput ρ j hj m r hr0 hr1 g v hG hV hE hEv
  have hSL:‖(s:ℂ)*actualPhysicalPinnedAnchorForm ρ j L v‖≤‖actualPhysicalPinnedAnchorForm ρ j L v‖:=by
    rw [norm_mul];simpa using mul_le_mul_of_nonneg_right hscalar (norm_nonneg _)
  change ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j H v‖^2)≤_
  rw [he,actualPhysicalPinnedAnchorFormSub,actualPhysicalPinnedAnchorFormScale]
  have hreal:‖actualPhysicalPinnedAnchorForm ρ j (F L) v-(s:ℂ)*actualPhysicalPinnedAnchorForm ρ j L v‖≤
      ‖actualPhysicalPinnedAnchorForm ρ j (F L) v‖+‖actualPhysicalPinnedAnchorForm ρ j L v‖:=
    (norm_sub_le _ _).trans (add_le_add_left hSL _)
  apply (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hreal)).trans
  have hh:(‖actualPhysicalPinnedAnchorForm ρ j (F L) v‖+‖actualPhysicalPinnedAnchorForm ρ j L v‖)^2≤
      2*(‖actualPhysicalPinnedAnchorForm ρ j (F L) v‖^2+‖actualPhysicalPinnedAnchorForm ρ j L v‖^2):=by
    nlinarith [sq_nonneg (‖actualPhysicalPinnedAnchorForm ρ j (F L) v‖-‖actualPhysicalPinnedAnchorForm ρ j L v‖)]
  apply (ENNReal.ofReal_le_ofReal hh).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply (mul_le_mul_left' (add_le_add hFL hL) 2).trans_eq
  unfold K
  ring

#print axioms actualPhysicalPinnedAnchorMixedCutoffLowBound
end
end ASEPTwoPin
