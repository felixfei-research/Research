import ASEP1DLineDynkinOrthogonal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
theorem lineDynkinIncrement_add (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineDynkinIncrement m S hS p hp L hL hZ F 0 (s+d) ω=
      lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω+lineDynkinIncrement m S hS p hp L hL hZ F s d ω:=by
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let g:=fun v:ℝ=>G.1 (lineObserved m S ω v.toNNReal)
  obtain ⟨B,hB⟩:=G.2.2.1
  have hm:Measurable g:=by
    have E:Measurable (fun v:ℝ=>(ω,v.toNNReal):ℝ→PathTime S):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have hg0:Measurable (fun q:PathTime S=>G.1 (lineObserved m S q.1 q.2)):=G.2.1.comp (lineObserved_jointMeasurable m S)
    change Measurable ((fun q:PathTime S=>G.1 (lineObserved m S q.1 q.2)) ∘ (fun v:ℝ=>(ω,v.toNNReal)))
    exact hg0.comp E
  have hi(a b:ℝ):IntervalIntegrable g volume a b:=by
    constructor <;> apply Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable B <;>
      exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hB _
  unfold lineDynkinIncrement
  simp only [zero_add,NNReal.coe_zero]
  change _- (∫v in 0..((s+d:NNReal):ℝ),g v)= _- (∫v in 0..(s:ℝ),g v)+(_-(∫v in (s:ℝ)..((s+d:NNReal):ℝ),g v))
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 (s:ℝ)) (hi (s:ℝ) ((s+d:NNReal):ℝ))]
  ring
theorem lineDynkinIncrement_energyAdd (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal):
    (∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 (s+d) ω)^2∂pathLaw S ρ hρ hρ1 p hp)=
      (∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω)^2∂pathLaw S ρ hρ hρ1 p hp)+
      (∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F s d ω)^2∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let a:=lineDynkinIncrement m S hS p hp L hL hZ F 0 s
  let b:=lineDynkinIncrement m S hS p hp L hL hZ F s d
  have ha:=lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F 0 s
  have hb:=lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F s d
  have hAA:Integrable (fun ω=>a ω^2) μ:=by simpa only [pow_two] using ha.integrable_mul ha
  have hBB:Integrable (fun ω=>b ω^2) μ:=by simpa only [pow_two] using hb.integrable_mul hb
  have hAB:Integrable (fun ω=>a ω*b ω) μ:=ha.integrable_mul hb
  simp_rw [lineDynkinIncrement_add m S hS p hp L hL hZ F s d]
  change (∫ω,(a ω+b ω)^2∂μ)=_
  have H:∀ω,(a ω+b ω)^2=((fun ω=>a ω^2)+(fun ω=>b ω^2)) ω+2*(a ω*b ω):=by intro ω;simp only [Pi.add_apply];ring
  simp_rw [H]
  rw [integral_add (hAA.add hBB) (hAB.const_mul 2)]
  have E:=integral_add hAA hBB
  change (∫ω,((fun ω=>a ω^2)+(fun ω=>b ω^2)) ω∂μ)=_ at E
  rw [E,integral_const_mul]
  change _+2*(∫ω,lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω*lineDynkinIncrement m S hS p hp L hL hZ F s d ω∂μ)=_
  rw [lineDynkinIncrement_crossZero m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d]
  ring
#print axioms lineDynkinIncrement_add
#print axioms lineDynkinIncrement_energyAdd
end
end ASEP1D
