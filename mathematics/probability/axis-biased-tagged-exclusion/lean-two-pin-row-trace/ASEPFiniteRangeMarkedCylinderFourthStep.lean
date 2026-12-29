import ASEPFiniteRangeMarkedCylinderConditionalSquare
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCylinderIncrementBoundConst (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖

theorem asepFiniteRangeMarkedCylinderFourthStep (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (r s d:NNReal) (hrs:r≤s) (hd:d≤1):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
    let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
    let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
    (∫a,(M (s+d) a-M r a)^4 ∂μ)≤(∫a,(M s a-M r a)^4 ∂μ)+
      8*((d:ℝ)*C)*(∫a,(M s a-M r a)^2 ∂μ)+3*K^2*((d:ℝ)*C):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let X:=fun a=>M s a-M r a
  let Y:=fun a=>M (s+d) a-M s a
  let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
  let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
  have hK:0≤K:=by unfold K asepFiniteRangeMarkedCylinderIncrementBoundConst;positivity
  have hC:0≤C:=norm_nonneg _
  let B:=2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+((s-r:NNReal):ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  have hB:0≤B:=by unfold B;positivity
  have hX:∀ᵐa ∂μ,|X a|≤B:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    have H:=asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g r (s-r) a
    rw [←ha r (s-r),add_tsub_cancel_of_le hrs] at H
    exact H
  have hY:∀ᵐa ∂μ,|Y a|≤K:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    have H:=asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g s d a
    rw [←ha s d] at H
    change |Y a|≤ _ at H
    unfold K asepFiniteRangeMarkedCylinderIncrementBoundConst
    exact H.trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hd)) _)
  have hXM: @StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D s) X:=
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s).sub ((asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g r).mono (asepFiniteRangeMarkedNaturalPastMono D hrs))
  have hYM:StronglyMeasurable Y:=((asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g (s+d)).mono (asepFiniteRangeMarkedNaturalPastLE D _)).sub
    ((asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s).mono (asepFiniteRangeMarkedNaturalPastLE D _))
  have hXM':StronglyMeasurable X:=hXM.mono (asepFiniteRangeMarkedNaturalPastLE D _)
  have hXI (m:ℕ):Integrable (fun a=>X a^m) μ:=by
    apply Integrable.of_bound (hXM'.pow m).aestronglyMeasurable (B^m)
    filter_upwards [hX] with a ha
    simp only [Real.norm_eq_abs,Pi.pow_apply,Pi.add_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hYI (m:ℕ):Integrable (fun a=>Y a^m) μ:=by
    apply Integrable.of_bound (hYM.pow m).aestronglyMeasurable (K^m)
    filter_upwards [hY] with a ha
    simp only [Real.norm_eq_abs,Pi.pow_apply,Pi.add_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hProd (l m:ℕ):Integrable (fun a=>X a^l*Y a^m) μ:=by
    apply Integrable.of_bound ((hXM'.pow l).mul (hYM.pow m)).aestronglyMeasurable (B^l*K^m)
    filter_upwards [hX,hY] with a hx hy
    simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by positivity)
  have hSum:Integrable (fun a=>(X a+Y a)^4) μ:=by
    apply Integrable.of_bound ((hXM'.add hYM).pow 4).aestronglyMeasurable ((B+K)^4)
    filter_upwards [hX,hY] with a hx hy
    simp only [Real.norm_eq_abs,Pi.pow_apply,Pi.add_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hx hy)) _
  have hZero:∀A:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) A→∫a in A,Y a ∂μ=0:=by
    intro A hA
    unfold Y
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g (s+d)).integrableOn (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g s).integrableOn,
      (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA,sub_self]
  have hO:=actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ Y
    (by simpa using hYI 1) hZero (fun a=>X a^3) (hXM.pow 3) (by simpa using hProd 3 1)
  have hSq:=asepFiniteRangeMarkedCylinderConditionalSquare D hD0 ρ hρ hρ1 p hp hpos V g hg hR s d (fun a=>X a^2) (hXM.pow 2) (B^2) (sq_nonneg _)
    (by filter_upwards [hX] with a ha;exact ⟨sq_nonneg _,by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr ha⟩)
  have hV:=asepFiniteRangeMarkedCylinderConditionalSquare D hD0 ρ hρ hρ1 p hp hpos V g hg hR s d (fun _=>1) stronglyMeasurable_const 1 zero_le_one
    (Eventually.of_forall fun _=>⟨zero_le_one,le_rfl⟩)
  dsimp only at hSq hV
  simp only [one_mul,integral_const,measureReal_univ_eq_one,one_smul,mul_one] at hV
  have H:=actualPalmBoundedFourthStep μ X Y (hXI 4) (by simpa using hProd 3 1) (hProd 2 2) (hYI 2) hSum K ((d:ℝ)*C) hK (by positivity) hY hO hSq hV
  have he:∀a,X a+Y a=M (s+d) a-M r a:=fun a=>by unfold X Y;ring
  simp_rw [he] at H
  exact H

#print axioms asepFiniteRangeMarkedCylinderIncrementBoundConst
#print axioms asepFiniteRangeMarkedCylinderFourthStep
end
end ASEPTwoPin
