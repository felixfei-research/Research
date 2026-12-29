import ASEPActualPalmMarkedCylinderConditionalSquare
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCylinderIncrementBoundConst (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  2*‖actualPalmMarkedEnvCylinder ρ V g‖+‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖

theorem actualPalmMarkedCylinderFourthStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (r s d:NNReal) (hrs:r≤s) (hd:d≤1):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let M:=actualPalmMarkedEnvMartingale ρ p V g
    let K:=actualPalmMarkedCylinderIncrementBoundConst ρ p V g
    let C:=‖actualPalmMarkedCylinderBracketObs ρ p V g‖
    (∫a,(M (s+d) a-M r a)^4 ∂μ)≤(∫a,(M s a-M r a)^4 ∂μ)+
      8*((d:ℝ)*C)*(∫a,(M s a-M r a)^2 ∂μ)+3*K^2*((d:ℝ)*C):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  let X:=fun a=>M s a-M r a
  let Y:=fun a=>M (s+d) a-M s a
  let K:=actualPalmMarkedCylinderIncrementBoundConst ρ p V g
  let C:=‖actualPalmMarkedCylinderBracketObs ρ p V g‖
  have hK:0≤K:=by unfold K actualPalmMarkedCylinderIncrementBoundConst;positivity
  have hC:0≤C:=norm_nonneg _
  let B:=2*‖actualPalmMarkedEnvCylinder ρ V g‖+((s-r:NNReal):ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖
  have hB:0≤B:=by unfold B;positivity
  have hX:∀ᵐa ∂μ,|X a|≤B:=by
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    have H:=actualPalmMarkedEnvDynkinIncrementBound ρ p V g r (s-r) a
    rw [←ha r (s-r),add_tsub_cancel_of_le hrs] at H
    exact H
  have hY:∀ᵐa ∂μ,|Y a|≤K:=by
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    have H:=actualPalmMarkedEnvDynkinIncrementBound ρ p V g s d a
    rw [←ha s d] at H
    change |Y a|≤ _ at H
    unfold K actualPalmMarkedCylinderIncrementBoundConst
    exact H.trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hd)) _)
  have hXM: @StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast s) X:=
    (actualPalmMarkedEnvMartingaleAdapted ρ p V g s).sub ((actualPalmMarkedEnvMartingaleAdapted ρ p V g r).mono (actualPalmMarkedNaturalPastMono hrs))
  have hYM:StronglyMeasurable Y:=((actualPalmMarkedEnvMartingaleAdapted ρ p V g (s+d)).mono (actualPalmMarkedNaturalPastLE _)).sub
    ((actualPalmMarkedEnvMartingaleAdapted ρ p V g s).mono (actualPalmMarkedNaturalPastLE _))
  have hXM':StronglyMeasurable X:=hXM.mono (actualPalmMarkedNaturalPastLE _)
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
  have hZero:∀A:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) A→∫a in A,Y a ∂μ=0:=by
    intro A hA
    unfold Y
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g (s+d)).integrableOn (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g s).integrableOn,
      (actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hg).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA,sub_self]
  have hO:=actualPalmIntegrablePastMultiplierZero (actualPalmMarkedNaturalPastLE s) μ Y
    (by simpa using hYI 1) hZero (fun a=>X a^3) (hXM.pow 3) (by simpa using hProd 3 1)
  have hSq:=actualPalmMarkedCylinderConditionalSquare ρ hρ hρ1 p hp hpos V g hg hR s d (fun a=>X a^2) (hXM.pow 2) (B^2) (sq_nonneg _)
    (by filter_upwards [hX] with a ha;exact ⟨sq_nonneg _,by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr ha⟩)
  have hV:=actualPalmMarkedCylinderConditionalSquare ρ hρ hρ1 p hp hpos V g hg hR s d (fun _=>1) stronglyMeasurable_const 1 zero_le_one
    (Eventually.of_forall fun _=>⟨zero_le_one,le_rfl⟩)
  dsimp only at hSq hV
  simp only [one_mul,integral_const,measureReal_univ_eq_one,one_smul,mul_one] at hV
  have H:=actualPalmBoundedFourthStep μ X Y (hXI 4) (by simpa using hProd 3 1) (hProd 2 2) (hYI 2) hSum K ((d:ℝ)*C) hK (by positivity) hY hO hSq hV
  have he:∀a,X a+Y a=M (s+d) a-M r a:=fun a=>by unfold X Y;ring
  simp_rw [he] at H
  exact H

#print axioms actualPalmMarkedCylinderIncrementBoundConst
#print axioms actualPalmMarkedCylinderFourthStep
end
end ASEPTwoPin
