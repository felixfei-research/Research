import ASEPFiniteRangeMarkedCylinderScale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedEnvCylinderScale (D:Finset Site) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (c:ℝ):
    asepFiniteRangeMarkedEnvCylinder D ρ V (fun B=>(c:ℂ)*g B)=(c:ℂ)•asepFiniteRangeMarkedEnvCylinder D ρ V g:=by
  apply Subtype.ext;apply lp.ext;funext z
  rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  exact actualCylinderEvalScale ρ _ V g z.1 (c:ℂ)

theorem asepFiniteRangeMarkedEnvCylinderGeneratorScale (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (fun B=>(c:ℂ)*g B))=
      (c:ℂ)•asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g):=by
  apply Subtype.ext;apply lp.ext;funext z
  rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  exact congrFun (asepFiniteRangeCylinderScaleGeneratorEval D ρ hρ hρ1 p V g hg c) z.1

theorem asepFiniteRangeMarkedSupIntegratedScale (D:Finset Site) (F:asepFiniteRangeMarkedSupClosure D) (s d:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath D) (c:ℝ):
    asepFiniteRangeMarkedSupIntegrated D ((c:ℂ)•F) s d a=c*asepFiniteRangeMarkedSupIntegrated D F s d a:=by
  unfold asepFiniteRangeMarkedSupIntegrated
  simp_rw [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  rw [intervalIntegral.integral_const_mul]

theorem asepFiniteRangeMarkedEnvMartingaleScaleAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedEnvMartingale D ρ p V (fun B=>(c:ℂ)*g B) t a=c*asepFiniteRangeMarkedEnvMartingale D ρ p V g t a:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (fun B=>(c:ℂ)*g B)),
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a H Hv
  intro t
  unfold asepFiniteRangeMarkedEnvMartingale
  dsimp only
  rw [H t,Hv t,asepFiniteRangeMarkedEnvCylinderScale,asepFiniteRangeMarkedEnvCylinderGeneratorScale D ρ hρ hρ1 p V g hg c,asepFiniteRangeMarkedSupIntegratedScale]
  simp only [Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  ring

theorem asepFiniteRangeMarkedCylinderMartingaleL2Scale (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (T:NNReal) (c:ℝ):
    asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V (fun B=>(c:ℂ)*g B) T=
      c • asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have he:asepFiniteRangeMarkedEnvMartingale D ρ p V (fun B=>(c:ℂ)*g B) T=ᵐ[μ]
      fun a=>c*asepFiniteRangeMarkedEnvMartingale D ρ p V g T a:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleScaleAE D ρ hρ hρ1 p hp hpos V g hg c] with a ha
    exact ha T
  unfold asepFiniteRangeMarkedCylinderMartingaleL2Vector
  rw [←MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ he

#print axioms asepFiniteRangeMarkedEnvCylinderScale
#print axioms asepFiniteRangeMarkedEnvCylinderGeneratorScale
#print axioms asepFiniteRangeMarkedSupIntegratedScale
#print axioms asepFiniteRangeMarkedEnvMartingaleScaleAE
#print axioms asepFiniteRangeMarkedCylinderMartingaleL2Scale
end
end ASEPTwoPin
