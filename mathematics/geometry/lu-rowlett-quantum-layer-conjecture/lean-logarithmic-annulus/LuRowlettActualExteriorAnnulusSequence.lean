import LuRowlettActualGaussBonnetEndRestriction
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

/-- A single actual annulus sequence tending to the puncture, contained in
the end chart and exterior to the growing intrinsic balls. This is chosen
from cocompact escape, not an assumed compatible sequence. -/
theorem actualExteriorAnnulusSequence {P:Type*} [MetricSpace P] [ProperSpace P]
    (chart:OpenPartialHomeomorph P ℂ) (o:P)
    (hEscape:Tendsto chart.symm (𝓝[({0}:Set ℂ)ᶜ] 0) (cocompact P))
    (ε:ℝ) (hε:0<ε) (hTarget:∀ z:ℂ,0<‖z‖→‖z‖<ε→z∈chart.target):
    ∃ rad:ℕ→{r:ℝ // 0<r},Tendsto rad atTop positiveRadiusFilter ∧
      (∀ k, (rad k).val • closedAnnulus⊆chart.target) ∧
      (∀ k,∀ z∈(rad k).val • closedAnnulus,(k:ℝ)<dist (chart.symm z) o) := by
  have hChoice:∀ k:ℕ,∃ r:{r:ℝ // 0<r},r.val≤1/((k:ℝ)+1) ∧
      r.val • closedAnnulus⊆chart.target ∧
      (∀ z∈r.val • closedAnnulus,(k:ℝ)<dist (chart.symm z) o):=by
    intro k
    have he:=hEscape.eventually (show ∀ᶠ x in cocompact P,x∈(closedBall o (k:ℝ))ᶜ from (isCompact_closedBall o _).compl_mem_cocompact)
    obtain ⟨δ,hδ,hU⟩:=Metric.mem_nhdsWithin_iff.mp he
    let r:=min (min (ε/4) (δ/4)) (1/((k:ℝ)+1))
    have hr:0<r:=lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    have hrδ:r≤δ/4:=(min_le_left _ _).trans (min_le_right _ _)
    have hrε:r≤ε/4:=(min_le_left _ _).trans (min_le_left _ _)
    have hNear:∀ z∈r • closedAnnulus,0<‖z‖ ∧ ‖z‖<ε ∧ ‖z‖<δ:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=Set.mem_smul_set.mp hz
      have h1:1≤‖w‖:=hw.1
      have h2:‖w‖≤2:=hw.2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      refine ⟨mul_pos hr (by linarith),?_,?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
    refine ⟨⟨r,hr⟩,min_le_right _ _,fun z hz=>hTarget z (hNear z hz).1 (hNear z hz).2.1,?_⟩
    intro z hz
    have hBall:z∈ball (0:ℂ) δ∩({0}:Set ℂ)ᶜ:=by
      refine ⟨?_,?_⟩
      · rw [mem_ball,dist_zero_right];exact (hNear z hz).2.2
      · change z≠0;exact norm_pos_iff.mp (hNear z hz).1
    exact lt_of_not_ge (hU hBall)
  choose rad hrad hChart hOutside using hChoice
  refine ⟨rad,?_,hChart,hOutside⟩
  unfold positiveRadiusFilter
  apply tendsto_comap_iff.2
  apply tendsto_nhdsWithin_iff.2
  exact ⟨squeeze_zero (fun k=>(rad k).property.le) hrad tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun k=>(rad k).property)⟩

#print axioms actualExteriorAnnulusSequence
end
end LuRowlettLogPotential
