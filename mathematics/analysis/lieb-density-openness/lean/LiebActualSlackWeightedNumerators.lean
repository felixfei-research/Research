import LiebActualBJointStrongGraph

/-! Literal physical weighted theta/h Cartesian numerators, with
actual min jets and density-node locality. These numerators are
ordinary L²; their quotients need not be globally unweighted L². -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualWeightedThetaJet (δ : ℝ) (r s : ActualPhysicalRootApprox d) (j : J) (x:E) :=
  slackC δ*(actualPhysicalMinJet r s j x-slackMinRatio (r.f x) (s.f x)*r.df j x)
def actualWeightedHJet (δ : ℝ) (r s : ActualPhysicalRootApprox d) (j : J) (x:E) :=
  -(slackTheta δ (r.f x) (s.f x)/slackH δ (r.f x) (s.f x))*actualWeightedThetaJet δ r s j x

theorem actual_weighted_theta_jet_nodes (δ : ℝ) (r s : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hs : ∀ x,0≤s.f x) (j:J) :
    ∀ᵐ x ∂volume,r.f x=0→actualWeightedThetaJet δ r s j x=0 := by
  filter_upwards [actual_physical_root_jet_locality r j,actual_physical_min_jet_nodes r s hr hs j] with x hx hy hz
  have hm : min (r.f x) (s.f x)=0 := by rw [hz,min_eq_left (hs x)]
  simp [actualWeightedThetaJet,hy hm,hx hz]

theorem actual_weighted_slack_jet_data (δ : ℝ) (r s : ActualPhysicalRootApprox d)
    (hδ : 0<δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r.f x) (hs : ∀ x,0≤s.f x) (j:J) :
    Measurable (actualWeightedThetaJet δ r s j) ∧ MemLp (actualWeightedThetaJet δ r s j) 2 ∧
    Measurable (actualWeightedHJet δ r s j) ∧ MemLp (actualWeightedHJet δ r s j) 2 ∧
    (∀ᵐ x ∂volume,r.f x=0→actualWeightedThetaJet δ r s j x=0 ∧ actualWeightedHJet δ r s j x=0) := by
  let B x := slackMinRatio (r.f x) (s.f x)
  have hb : Measurable B := ((r.fMeasure.min s.fMeasure).div r.fMeasure).ite (measurableSet_lt measurable_const r.fMeasure) measurable_const
  have hm : Measurable (actualPhysicalMinJet r s j) := (s.dfMeasure j).ite (measurableSet_lt s.fMeasure r.fMeasure) (r.dfMeasure j)
  have hθ : Measurable (actualWeightedThetaJet δ r s j) :=
    measurable_const.mul (hm.sub (hb.mul (r.dfMeasure j)))
  have hT : MemLp (fun x=>B x*r.df j x) 2 := by
    apply (r.dfMem j).of_le_mul (hb.aestronglyMeasurable.mul (r.dfMem j).aestronglyMeasurable) (c:=1)
    filter_upwards [] with x
    have h := actual_slack_min_ratio_bounds (r.f x) (s.f x) (hr x) (hs x)
    change ‖B x*r.df j x‖≤_
    rw [norm_mul,Real.norm_of_nonneg h.1,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have h0 : MemLp (actualWeightedThetaJet δ r s j) 2 := by
    have h := ((actual_physical_min_jet_mem r s j).sub hT).const_smul (slackC δ)
    exact h
  let C x := -(slackTheta δ (r.f x) (s.f x)/slackH δ (r.f x) (s.f x))
  have hc : Measurable C := ((actual_slack_theta_measurable δ r.f s.f r.fMeasure s.fMeasure).div
    (actual_slack_h_measurable δ r.f s.f r.fMeasure s.fMeasure)).neg
  have h1 : MemLp (actualWeightedHJet δ r s j) 2 := by
    apply h0.of_le_mul (hc.aestronglyMeasurable.mul hθ.aestronglyMeasurable) (c:=1/δ)
    filter_upwards [] with x
    have h := actual_slack_partition_bounds δ (r.f x) (s.f x) hδ.le hδ1 (hr x) (hs x)
    have hh : 0<slackH δ (r.f x) (s.f x) := hδ.trans_le h.2.2.2.2.2.1
    change ‖C x*actualWeightedThetaJet δ r s j x‖≤_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold C
    rw [norm_neg,Real.norm_of_nonneg (div_nonneg h.1 hh.le)]
    exact (div_le_div_iff₀ hh hδ).mpr ((mul_le_of_le_one_left hδ.le h.2.1).trans (by simpa using h.2.2.2.2.2.1))
  refine ⟨hθ,h0,hc.mul hθ,h1,?_⟩
  filter_upwards [actual_weighted_theta_jet_nodes δ r s hr hs j] with x hx hz
  exact ⟨hx hz,by simp [actualWeightedHJet,hx hz]⟩
#print axioms actual_weighted_theta_jet_nodes
#print axioms actual_weighted_slack_jet_data
end LiebFiniteSpinSewing
