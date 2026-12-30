import ASEP1DLineEndpointEnergyError
import ASEPActualPalmMarkedEnvironmentIncrementEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem integralSquarePerturbationBound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X Y:α→ℝ) (hX:Integrable (fun a=>X a^2) μ) (hM:Integrable (fun a=>(X a-Y a)^2) μ)
    (C ε:ℝ) (hC:0≤C) (hε:0<ε) (hY:∀a,|Y a|≤C):
    |(∫a,(X a-Y a)^2∂μ)-(∫a,X a^2∂μ)|≤ε*(∫a,X a^2∂μ)+(1+ε⁻¹)*C^2:=by
  rw [←integral_sub hM hX,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hBound:Integrable (fun a=>ε*X a^2+(1+ε⁻¹)*C^2) μ:=(hX.const_mul ε).add (integrable_const _)
  calc
    _≤∫a,ε*X a^2+(1+ε⁻¹)*C^2∂μ:=by
      apply integral_mono_ae (hM.sub hX).norm hBound
      apply Eventually.of_forall;intro a
      change ‖(X a-Y a)^2-X a^2‖≤_
      rw [Real.norm_eq_abs]
      have hY2: (Y a)^2≤C^2:=by rw [←sq_abs (Y a)];exact (sq_le_sq₀ (abs_nonneg _) hC).mpr (hY a)
      exact (actualPalmSquarePerturbationBound (X a) (Y a) ε hε).trans (add_le_add_left (mul_le_mul_of_nonneg_left hY2 (by positivity:0≤1+ε⁻¹)) _)
    _=_:=by rw [integral_add (hX.const_mul ε) (integrable_const _),integral_const_mul,integral_const];simp
theorem lineDynkinIncrement_uniformEnergyError (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (ε:ℝ) (hε:0<ε):
    let A:= -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))
    ∃K:ℝ,0≤K∧∀s d:NNReal,
      |(∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F s d ω)^2∂pathLaw S ρ hρ hρ1 p hp)-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2:=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let H:=lineGeneratorLinear m S hS p hp L hL hZ G
  obtain ⟨C,hC⟩:=F.2.2.1
  obtain ⟨B,hB⟩:=G.2.2.1
  obtain ⟨D,hD⟩:=H.2.2.1
  have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
  have hB0:0≤B:=(abs_nonneg _).trans (hB (fun _=>false))
  have hD0:0≤D:=(abs_nonneg _).trans (hD (fun _=>false))
  let K:=(ε+1)*(2*C*D)+(1+ε⁻¹)*B^2
  refine ⟨K,by unfold K;positivity,?_⟩
  intro s d
  let X:=fun ω=>F.1 (lineObserved m S ω (s+d))-F.1 (lineObserved m S ω s)
  let Y:=fun ω=>∫v in (s:ℝ)..((s+d:NNReal):ℝ),G.1 (lineObserved m S ω v.toNNReal)
  let A:= -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)
  let Q:=∫ω,(X ω)^2∂μ
  let M:=∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F s d ω)^2∂μ
  have hF(t:NNReal):Measurable (fun ω=>F.1 (lineObserved m S ω t)):=F.2.1.comp ((lineObserved_adapted m S t).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  have hXM:Measurable X:=(hF (s+d)).sub (hF s)
  have hXI:MemLp X 2 μ:=MemLp.of_bound hXM.stronglyMeasurable.aestronglyMeasurable (2*C) (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact (abs_sub _ _).trans (by linarith [hC (lineObserved m S ω (s+d)),hC (lineObserved m S ω s)]))
  have hX:Integrable (fun ω=>(X ω)^2) μ:=by simpa only [pow_two] using hXI.integrable_mul hXI
  have hMI:=lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F s d
  have hM:Integrable (fun ω=>(X ω-Y ω)^2) μ:=by change Integrable (fun ω=>(lineDynkinIncrement m S hS p hp L hL hZ F s d ω)^2) μ;simpa only [pow_two] using hMI.integrable_mul hMI
  have hY:∀ω,|Y ω|≤B*(d:ℝ):=by
    intro ω
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=((s+d:NNReal):ℝ)) (C:=B) (f:=fun v=>G.1 (lineObserved m S ω v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact hB _)
    rw [Real.norm_eq_abs,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)] at H
    exact H
  have E1:=integralSquarePerturbationBound μ X Y hX hM (B*(d:ℝ)) ε (by positivity) hε hY
  change |M-Q|≤ε*Q+(1+ε⁻¹)*(B*(d:ℝ))^2 at E1
  have E2:=lineObserved_endpointEnergyError m S hS ρ hρ hρ1 p hp hpos L hL hZ F C D hC hD s d
  change |Q-A*(d:ℝ)|≤2*C*D*(d:ℝ)^2 at E2
  have HQ:Q≤ |A| *(d:ℝ)+2*C*D*(d:ℝ)^2:=by linarith only [le_abs_self (Q-A*(d:ℝ)),E2,mul_le_mul_of_nonneg_right (le_abs_self A) (NNReal.coe_nonneg d)]
  change |M-A*(d:ℝ)|≤_
  calc
    _≤|M-Q|+|Q-A*(d:ℝ)|:=abs_sub_le _ _ _
    _≤_:=by unfold K; nlinarith only [E1,E2,mul_le_mul_of_nonneg_left HQ hε.le]
#print axioms integralSquarePerturbationBound
#print axioms lineDynkinIncrement_uniformEnergyError
end
end ASEP1D
