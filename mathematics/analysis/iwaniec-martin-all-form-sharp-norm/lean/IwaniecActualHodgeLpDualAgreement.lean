import IwaniecActualHodgeLpBelowTwo
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I

theorem actual_Hodge_Lp_dual_agreement (p q:ℝ)
    [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
    (hpq:p.HolderConjugate q) (hq:2<q) (f g:V→W)
    (hf:MemLp f (ENNReal.ofReal q) volume) (hg:MemLp g (ENNReal.ofReal p) volume)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume) :
    (∫ x:V,inner ℂ (f x) (actualHodgeLpBelow p q hpq hq (hg.toLp g) x)) =
      ∫ x:V,inner ℂ (actualHodgeLpUpper q hq (hf.toLp f) x) (g x) := by
  have hF:=actual_Hodge_Lp_intersection_agreement q hq f hf hf2
  have hG:=actual_Hodge_Lp_below_intersection_ae p q hpq hq g hg hg2
  have h2:=actual_Hodge_L2_integral_selfadjoint (hf2.toLp f) (hg2.toLp g)
  calc
    _=∫ x:V,inner ℂ (hf2.toLp f x) (actualHodgeL2 (hg2.toLp g) x) := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp,hG] with x hx hy
      rw [hx,hy]
    _=∫ x:V,inner ℂ (actualHodgeL2 (hf2.toLp f) x) (hg2.toLp g x) := h2.symm
    _=_ := by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp,hF] with x hx hy
      rw [hx,hy]

theorem actual_Hodge_Lp_dual_cross_intersection (p q r:ℝ)
    [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
    [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal r)]
    (hpq:p.HolderConjugate q) (hq:2<q) (hr:2<r) (f:V→W)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hrf:MemLp f (ENNReal.ofReal r) volume) :
    actualHodgeLpBelow p q hpq hq (hf.toLp f)=ᵐ[volume] actualHodgeLpUpper r hr (hrf.toLp f) := by
  letI:MeasurableSpace W:=borel W
  letI:BorelSpace W:=⟨rfl⟩
  obtain ⟨g,_,hg,hgr⟩:=actual_joint_Schwartz_limit f (ENNReal.ofReal p) (ENNReal.ofReal r) (by simp) (by simp) hf hrf
  have hP:=(actualHodgeLpBelow (n:=n) p q hpq hq).continuous.continuousAt.tendsto.comp hg
  have hR:=(actualHodgeLpUpper (n:=n) r hr).continuous.continuousAt.tendsto.comp hgr
  exact actual_Lp_joint_limit_ae _ _ _ _ hP hR (fun j=>(actual_Hodge_Lp_below_Schwartz_ae p q hpq hq (g j)).trans
    (actual_Hodge_Lp_schwartz_agreement r hr (g j)).symm)

#print axioms IwaniecMartin.actual_Hodge_Lp_dual_agreement
#print axioms IwaniecMartin.actual_Hodge_Lp_dual_cross_intersection
end IwaniecMartin
