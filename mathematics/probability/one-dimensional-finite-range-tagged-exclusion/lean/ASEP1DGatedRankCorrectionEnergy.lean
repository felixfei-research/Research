import ASEP1DActualRankDriftDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gatedPhysicalRankCorrection_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z k j:ℤ) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankCorrection (orderReroot η k) (u-orderPosition η k) z F j=gatedPhysicalRankCorrection η u z F (k+j):=by
  have hP:palmOccupation (orderReroot η k)=fun x=>palmOccupation η (orderPosition η k+x):=funext fun x=>orderReroot_palm η k hη.1 hη.2 x
  have he:orderReroot η k∈orderArrowGateSet (u-orderPosition η k) z↔η∈orderArrowGateSet u z:=by
    unfold orderArrowGateSet
    simp only [Set.mem_setOf_eq,hP]
    rw [show orderPosition η k+(u-orderPosition η k)=u by ring,show orderPosition η k+(u-orderPosition η k+z)=u+z by ring]
  unfold gatedPhysicalRankCorrection
  simp only [he]
  split_ifs
  · exact physicalRankCorrection_reroot η hη u z k j F
  · rfl
theorem gatedPhysicalRankCorrection_measurable (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun η=>gatedPhysicalRankCorrection η u z F j):=by
  unfold gatedPhysicalRankCorrection
  exact Measurable.ite (orderArrowGate_measurable u z) (physicalRankCorrection_measurable u z j F hF) measurable_const
theorem gatedPhysicalRankCorrection_bound (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C):
    |gatedPhysicalRankCorrection η u z F j|≤localRankJumpBound u z+2*C:=by
  unfold gatedPhysicalRankCorrection
  split_ifs
  · exact physicalRankCorrection_bound η u z j F C hC
  · rw [abs_zero]
    linarith [localRankJumpBound_nonneg u z,(abs_nonneg (F η)).trans (hC η)]
theorem gatedPhysicalRankCorrection_sq_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Integrable (fun η=>(gatedPhysicalRankCorrection η u z F j)^2) (palmMeasure ρ hρ hρ1):=by
  apply boundedMeasurable_integrable ρ hρ hρ1 _ ((gatedPhysicalRankCorrection_measurable u z j F hF).pow_const 2) ((localRankJumpBound u z+2*C)^2)
  intro η
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (gatedPhysicalRankCorrection_bound η u z j F C hC) 2
theorem gatedPhysicalRankCorrection_sq_shiftBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (u z j:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,(gatedPhysicalRankCorrection η u z F j)^2 ∂palmMeasure ρ hρ hρ1)≤
      ∑v∈orderShiftRange z,∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let T:=fun η:ℤ→Bool=>orderReroot η j
  let G:=fun η:ℤ→Bool=>∑v∈orderShiftRange z,(gatedPhysicalRankCorrection η v z F 0)^2
  have hT:Measurable T:=orderReroot_variable_measurable id _ measurable_id measurable_const
  have hG:Measurable G:=Finset.measurable_sum _ fun v hv=>(gatedPhysicalRankCorrection_measurable v z 0 F hF).pow_const 2
  have hGI:Integrable G μ:=integrable_finset_sum _ fun v hv=>gatedPhysicalRankCorrection_sq_integrable ρ hρ hρ1 v z 0 F hF C hC
  have hMap:Measure.map T μ=μ:=orderReroot_preservesPalm ρ hρ hρ1 j
  have hGT:Integrable (G∘T) μ:=Integrable.comp_measurable (by rw [hMap];exact hGI) hT
  have H:(∫η,(gatedPhysicalRankCorrection η u z F j)^2 ∂μ)≤∫η,G (T η) ∂μ:=by
    apply integral_mono_ae (gatedPhysicalRankCorrection_sq_integrable ρ hρ hρ1 u z j F hF C hC) hGT
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    change (gatedPhysicalRankCorrection η u z F j)^2≤G (T η)
    have H:=gatedPhysicalRankCorrection_reroot η ⟨hr,hl⟩ u z j 0 F
    rw [add_zero] at H
    rw [←H]
    let v:=u-orderPosition η j
    change (gatedPhysicalRankCorrection (T η) v z F 0)^2≤_
    by_cases hv:v∈orderShiftRange z
    · exact Finset.single_le_sum (f:=fun v=>(gatedPhysicalRankCorrection (T η) v z F 0)^2) (fun v hv=>sq_nonneg _) hv
    · have hfar:|z| < |v|:=by unfold orderShiftRange at hv;rw [Finset.mem_Icc,←abs_le] at hv;omega
      rw [gatedPhysicalRankCorrection_zero_far (T η) v z hfar F,zero_pow (by norm_num)]
      exact Finset.sum_nonneg fun v hv=>sq_nonneg _
  rw [←integral_map hT.aemeasurable hG.aestronglyMeasurable,hMap] at H
  rw [integral_finset_sum _ (fun v hv=>gatedPhysicalRankCorrection_sq_integrable ρ hρ hρ1 v z 0 F hF C hC)] at H
  exact H
#print axioms gatedPhysicalRankCorrection_reroot
#print axioms gatedPhysicalRankCorrection_measurable
#print axioms gatedPhysicalRankCorrection_bound
#print axioms gatedPhysicalRankCorrection_sq_integrable
#print axioms gatedPhysicalRankCorrection_sq_shiftBound
end
end ASEP1D
