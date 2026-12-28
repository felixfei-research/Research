import LuRowlettActualTestIntegrationByParts
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

theorem planarScalarLpInner (a b:ℝ×ℝ→ℝ) (ha:MemLp a 2 planarMeasure) (hb:MemLp b 2 planarMeasure) :
    ⟪planarScalarLp a ha,planarScalarLp b hb⟫_ℝ=∫ w in annulus,onComplex a w*onComplex b w := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(onComplexMemLp2 a ha).coeFn_toLp,(onComplexMemLp2 b hb).coeFn_toLp] with w hwa hwb
  change ⟪(planarScalarLp a ha) w,(planarScalarLp b hb) w⟫_ℝ=_
  rw [show (planarScalarLp a ha) w=onComplex a w from hwa,show (planarScalarLp b hb) w=onComplex b w from hwb]
  simp [mul_comm]

theorem actualTestPairingX (A B:AnnularSmoothTest) :
    ⟪A.value,B.grad.1⟫_ℝ= -⟪A.grad.1,B.value⟫_ℝ := by
  change ⟪planarScalarLp A.φ A.φL2,planarScalarLp B.dx B.dxL2⟫_ℝ= -⟪planarScalarLp A.dx A.dxL2,planarScalarLp B.φ B.φL2⟫_ℝ
  rw [planarScalarLpInner,planarScalarLpInner]
  exact annularTestIntegrationByPartsX A B

theorem actualTestPairingY (A B:AnnularSmoothTest) :
    ⟪A.value,B.grad.2⟫_ℝ= -⟪A.grad.2,B.value⟫_ℝ := by
  change ⟪planarScalarLp A.φ A.φL2,planarScalarLp B.dy B.dyL2⟫_ℝ= -⟪planarScalarLp A.dy A.dyL2,planarScalarLp B.φ B.φL2⟫_ℝ
  rw [planarScalarLpInner,planarScalarLpInner]
  exact annularTestIntegrationByPartsY A B

theorem closedGradientValueWeakX (v:closedAnnularTestGradients) (T:AnnularSmoothTest) :
    ⟪closedGradientValueCLM v,T.grad.1⟫_ℝ= -⟪v.val.1,T.value⟫_ℝ := by
  have h1:Continuous (fun w:closedAnnularTestGradients=>⟪closedGradientValueCLM w,T.grad.1⟫_ℝ):=
    closedGradientValueCLM.continuous.inner continuous_const
  have hc:Continuous (fun w:AnnularGradientL2=>w.1):=
    (WithLp.prodContinuousLinearEquiv 2 ℝ AnnularScalarL2 AnnularScalarL2).continuous.fst
  have h2:Continuous (fun w:closedAnnularTestGradients=>-⟪w.val.1,T.value⟫_ℝ):=
    ((hc.comp continuous_subtype_val).inner continuous_const).neg
  refine gradientClosureDense.induction_on (p:=fun w:closedAnnularTestGradients=>⟪closedGradientValueCLM w,T.grad.1⟫_ℝ= -⟪w.val.1,T.value⟫_ℝ) v (isClosed_eq h1 h2) ?_
  intro w
  let A:=Classical.choose w.property
  have he:A.grad=w.val:=Classical.choose_spec w.property
  change ⟪closedGradientValueCLM (gradientClosureInclusion w),T.grad.1⟫_ℝ= -⟪w.val.1,T.value⟫_ℝ
  have hv:closedGradientValueCLM (gradientClosureInclusion w)=A.value:=by
    unfold closedGradientValueCLM; rw [ContinuousLinearMap.extend_eq]
    exact gradientTestValueEq A w he
  rw [hv,←he]
  exact actualTestPairingX A T

theorem closedGradientValueWeakY (v:closedAnnularTestGradients) (T:AnnularSmoothTest) :
    ⟪closedGradientValueCLM v,T.grad.2⟫_ℝ= -⟪v.val.2,T.value⟫_ℝ := by
  have h1:Continuous (fun w:closedAnnularTestGradients=>⟪closedGradientValueCLM w,T.grad.2⟫_ℝ):=
    closedGradientValueCLM.continuous.inner continuous_const
  have hc:Continuous (fun w:AnnularGradientL2=>w.2):=
    (WithLp.prodContinuousLinearEquiv 2 ℝ AnnularScalarL2 AnnularScalarL2).continuous.snd
  have h2:Continuous (fun w:closedAnnularTestGradients=>-⟪w.val.2,T.value⟫_ℝ):=
    ((hc.comp continuous_subtype_val).inner continuous_const).neg
  refine gradientClosureDense.induction_on (p:=fun w:closedAnnularTestGradients=>⟪closedGradientValueCLM w,T.grad.2⟫_ℝ= -⟪w.val.2,T.value⟫_ℝ) v (isClosed_eq h1 h2) ?_
  intro w
  let A:=Classical.choose w.property
  have he:A.grad=w.val:=Classical.choose_spec w.property
  change ⟪closedGradientValueCLM (gradientClosureInclusion w),T.grad.2⟫_ℝ= -⟪w.val.2,T.value⟫_ℝ
  have hv:closedGradientValueCLM (gradientClosureInclusion w)=A.value:=by
    unfold closedGradientValueCLM; rw [ContinuousLinearMap.extend_eq]
    exact gradientTestValueEq A w he
  rw [hv,←he]
  exact actualTestPairingY A T

/-- The exact Poisson correction reconstructed from the actual closed gradient
space has the weak coordinate derivatives against the actual smooth tests, not
only a formal pair of L² fields. -/
theorem poissonCorrectionWeakGradient (v:AnnularGradientL2) (T:AnnularSmoothTest) :
    ⟪poissonCorrectionValue v,T.grad.1⟫_ℝ= -⟪(poissonGradientCorrection v).1,T.value⟫_ℝ ∧
    ⟪poissonCorrectionValue v,T.grad.2⟫_ℝ= -⟪(poissonGradientCorrection v).2,T.value⟫_ℝ:=
  ⟨closedGradientValueWeakX ⟨poissonGradientCorrection v,Submodule.orthogonalProjectionFn_mem v⟩ T,
    closedGradientValueWeakY ⟨poissonGradientCorrection v,Submodule.orthogonalProjectionFn_mem v⟩ T⟩

/-- For actual L² weak gradients, subtracting the corrected value and gradient
gives a weakly harmonic pair. The vanishing statements are native as well. -/
theorem actualPoissonHarmonicRemainder {ι:Type*} {l:Filter ι}
    (Y:ι→AnnularScalarL2) (V:ι→AnnularGradientL2)
    (hweak:∀ i (T:AnnularSmoothTest),⟪Y i,T.grad.1⟫_ℝ= -⟪(V i).1,T.value⟫_ℝ ∧
      ⟪Y i,T.grad.2⟫_ℝ= -⟪(V i).2,T.value⟫_ℝ)
    (h:∀ ε>0,∀ᶠ i in l,∀ T:AnnularSmoothTest,|⟪V i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy) :
    (Tendsto (fun i=>poissonCorrectionValue (V i)) l (𝓝 0)) ∧
    (Tendsto (fun i=>poissonGradientCorrection (V i)) l (𝓝 0)) ∧
    (∀ i (T:AnnularSmoothTest),
      ⟪Y i-poissonCorrectionValue (V i),T.grad.1⟫_ℝ= -⟪(V i-poissonGradientCorrection (V i)).1,T.value⟫_ℝ ∧
      ⟪Y i-poissonCorrectionValue (V i),T.grad.2⟫_ℝ= -⟪(V i-poissonGradientCorrection (V i)).2,T.value⟫_ℝ ∧
      ⟪V i-poissonGradientCorrection (V i),T.grad⟫_ℝ=0) := by
  refine ⟨actualPoissonValueVanishing V h,(actualPoissonGradientVanishing V h).1,?_⟩
  intro i T
  obtain ⟨hx,hy⟩:=hweak i T
  obtain ⟨hcx,hcy⟩:=poissonCorrectionWeakGradient (V i) T
  refine ⟨?_,?_,poissonCorrectionOrthogonality (V i) T⟩
  · change ⟪Y i-poissonCorrectionValue (V i),T.grad.1⟫_ℝ= -⟪(V i).1-(poissonGradientCorrection (V i)).1,T.value⟫_ℝ
    rw [inner_sub_left,inner_sub_left,hx,hcx]; ring
  · change ⟪Y i-poissonCorrectionValue (V i),T.grad.2⟫_ℝ= -⟪(V i).2-(poissonGradientCorrection (V i)).2,T.value⟫_ℝ
    rw [inner_sub_left,inner_sub_left,hy,hcy]; ring

#print axioms poissonCorrectionWeakGradient
#print axioms actualPoissonHarmonicRemainder
end
end LuRowlettLogPotential
