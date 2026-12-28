import ASEPActualReferenceQ0Fiber
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceVecL2 (f:FiberPairLp):Summable fun B:Finset Site=>‖f B‖^2:=by
  simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)

theorem actualReferenceResolventLine (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (lam a:ℝ) (f:FiberPairLp):
    jointLineSeq n hn B hc (actualReferenceResolventOperator n lam a f)
      (actualReferenceVecL2 (actualReferenceResolventOperator n lam a f))=
    (lam:ℂ) • jointLineSeq n hn B hc f (actualReferenceVecL2 f)+
      (a:ℂ) • jointLineSeq n hn B hc (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f (actualReferenceVecL2 f)):=by
  apply Subtype.ext;funext p
  rw [lp.coeFn_add,lp.coeFn_smul,lp.coeFn_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [jointLineSeq_val,jointLineSeq_val,jointLineSeq_val]
  unfold actualReferenceResolventOperator
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  rw [lp.coeFn_add,lp.coeFn_smul,lp.coeFn_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem actualReferenceResolvent_fiber (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (lam a:ℝ) (f:FiberPairLp):
    (fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn (actualReferenceResolventOperator n lam a f)
      (actualReferenceVecL2 (actualReferenceResolventOperator n lam a f)) z B)=ᵐ[volume]
    (fun z=>(lam:ℂ)*actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z B+
      (a:ℂ)*actualReferenceQ0 n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z) B):=by
  let u:=jointLineSeq n hn B hc f (actualReferenceVecL2 f)
  let v:=jointLineSeq n hn B hc (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f (actualReferenceVecL2 f))
  have hline:=actualReferenceSpectrum_line n hn (actualReferenceResolventOperator n lam a f)
    (actualReferenceVecL2 (actualReferenceResolventOperator n lam a f)) B hc
  rw [actualReferenceResolventLine] at hline
  change (fun z:UnitTorus2=>mFourierBasis.repr.symm ((lam:ℂ) • u+(a:ℂ) • v) z)=ᵐ[volume] _ at hline
  rw [map_add,map_smul,map_smul] at hline
  have hu:=actualReferenceSpectrum_line n hn f (actualReferenceVecL2 f) B hc
  have hv:=actualReferenceSpectrum_line n hn (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f (actualReferenceVecL2 f)) B hc
  have hQ:=actualReferenceQ0_fiber n hn B hc f (actualReferenceVecL2 f)
  filter_upwards [hline,hu,hv,hQ,
    Lp.coeFn_add ((lam:ℂ) • jointMomentumSpectrum u) ((a:ℂ) • jointMomentumSpectrum v),
    Lp.coeFn_smul (lam:ℂ) (jointMomentumSpectrum u),Lp.coeFn_smul (a:ℂ) (jointMomentumSpectrum v)] with z hL hU hV hq hAdd hSmulU hSmulV
  change ((lam:ℂ) • jointMomentumSpectrum u+(a:ℂ) • jointMomentumSpectrum v) z=
    actualReferenceFiberOfSpectrum n hn (actualReferenceResolventOperator n lam a f) (actualReferenceVecL2 (actualReferenceResolventOperator n lam a f)) z B at hL
  change jointMomentumSpectrum u z=actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z B at hU
  change jointMomentumSpectrum v z=actualReferenceFiberOfSpectrum n hn (actualReferenceQ0 n f) (actualReferenceQ0_l2 n f (actualReferenceVecL2 f)) z B at hV
  rw [←hL,hAdd,Pi.add_apply,hSmulU,hSmulV,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hU,hV,hq]

theorem actualReferenceInverse_fiber_equation (n:ℕ) (hn:0<n) (lam a:ℝ) (hlam:0<lam) (ha:0≤a) (f:FiberPairLp):
    let g:=actualReferenceResolventInverse n lam a hlam ha f
    ∀ᵐ z:UnitTorus2 ∂volume,∀B:Finset Site,B.card=n→
      actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z B=
      (lam:ℂ)*actualReferenceFiberOfSpectrum n hn g (actualReferenceVecL2 g) z B+
      (a:ℂ)*actualReferenceQ0 n (actualReferenceFiberOfSpectrum n hn g (actualReferenceVecL2 g) z) B:=by
  intro g
  have he:actualReferenceResolventOperator n lam a g=f:=by
    change (actualReferenceResolventOperator n lam a*actualReferenceResolventInverse n lam a hlam ha) f=f
    rw [actualReferenceResolvent_mul_inverse,ContinuousLinearMap.one_apply]
  rw [ae_all_iff]
  intro B
  by_cases hc:B.card=n
  · filter_upwards [actualReferenceResolvent_fiber n hn B hc lam a g] with z hz _
    simpa only [he] using hz
  · exact Eventually.of_forall (fun _ h=>False.elim (hc h))

#print axioms actualReferenceInverse_fiber_equation
end
end ASEPTwoPin
