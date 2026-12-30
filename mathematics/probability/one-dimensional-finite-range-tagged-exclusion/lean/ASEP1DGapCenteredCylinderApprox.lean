import ASEP1DSpatialGridLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem gapL1_centeredCylinderApprox (μ:Measure (ℤ→ℕ)) [IsProbabilityMeasure μ] (u:Lp ℝ 1 μ)
    (hu:(∫g,u g∂μ)=0) (ε:ℝ) (hε:0<ε):
    ∃F:(ℤ→ℕ)→ℝ,∃V:Finset ℤ,∃C:ℝ,0≤C∧Measurable F∧gapCylinderSupport V F∧(∀g,|F g|≤C)∧
      (∫g,F g∂μ)=0∧(∫g,|u g-F g|∂μ)<ε:=by
  obtain ⟨f,V,C,hf,hV,hC,hErr⟩:=gapL1_finiteCylinderApprox μ u (ε/2) (by positivity)
  have hC0:0≤C:=(abs_nonneg (f (fun _=>0))).trans (hC _)
  let a:=∫g,f g∂μ
  have hfI:Integrable f μ:=Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs];exact hC g)
  have huI:Integrable u μ:=(Lp.memLp u).integrable (by norm_num)
  have ha:|a|≤∫g,|u g-f g|∂μ:=by
    have H:=norm_integral_le_integral_norm (μ:=μ) (f:=fun g=>u g-f g)
    rw [integral_sub huI hfI,hu,zero_sub,Real.norm_eq_abs,abs_neg] at H
    simpa only [Real.norm_eq_abs] using H
  let F:=fun g=>f g-a
  have hF:Measurable F:=hf.sub measurable_const
  have hFV:gapCylinderSupport V F:=by
    intro g g' h
    dsimp [F]
    rw [hV g g' h]
  refine ⟨F,V,C+|a|,by positivity,hF,hFV,fun g=>?_,?_,?_⟩
  · exact (abs_sub (f g) a).trans (add_le_add_right (hC g) _)
  · unfold F
    rw [integral_sub hfI (integrable_const _),integral_const]
    simp [Measure.real,a]
  · have hI1:Integrable (fun g=>|u g-f g|) μ:=(huI.sub hfI).abs
    have hI2:Integrable (fun g=>|u g-F g|) μ:=(huI.sub (hfI.sub (integrable_const _))).abs
    have H:=integral_mono hI2 (hI1.add (integrable_const |a|)) (fun g=>by
      change |u g-(f g-a)|≤|u g-f g|+|a|
      convert abs_add_le (u g-f g) a using 1 <;> ring_nf)
    simp only [Pi.add_apply] at H
    rw [integral_add hI1 (integrable_const _),integral_const] at H
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H
    linarith
#print axioms gapL1_centeredCylinderApprox
end
end ASEP1D
