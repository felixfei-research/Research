import LuRowlettCompactInverseCharts
open Set Filter Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- The actual contraction takes place in the intrinsic ball of radius 2L.
Compactness makes the pointwise local inverse charts usable on one grid. -/
theorem compactMetricLoopContraction {X Y:Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:X→Y) (b:X) (L:ℝ) (hL:0≤L) (γ:ℝ→X)
    (hγ:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (γ t) (γ u)≤L*|t-u|)
    (h0:γ 0=b) (h1:γ 1=b)
    (hF:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (F (γ t)) (F (γ u))≤dist (γ t) (γ u))
    (hFc:Continuous F) (hcont:Continuous (F ∘ γ))
    (hK:IsCompact (closedBall b (4*L+1)))
    (hchart:∀ x∈closedBall b (4*L+1),Nonempty (PointInverseChart F x)) :
    ∃ K:ℝ×ℝ→X,
      ContinuousOn K (unitIntervalSet×ˢ unitIntervalSet) ∧
      (∀ t∈unitIntervalSet,K (0,t)=b ∧ K (1,t)=γ t) ∧
      (∀ s∈unitIntervalSet,K (s,0)=b ∧ K (s,1)=b) ∧
      (∀ p∈unitIntervalSet×ˢ unitIntervalSet,dist (K p) b≤2*L ∧
        F (K p)=radialProjectedHomotopy F γ b p.1 p.2) := by
  obtain ⟨δ,⟨Q⟩⟩:=compactUniformCharts hK ⟨b,mem_closedBall_self (by linarith)⟩ hFc hchart
  exact quantitativeLoopContraction Q γ hL hγ h0 h1 hF hcont

/-- A based loop is essential within the indicated intrinsic neighborhood if
there is no continuous based contraction staying inside that neighborhood. -/
def essentialInBall {X:Type*} [MetricSpace X] (b:X) (radius:ℝ) (γ:ℝ→X) : Prop :=
  ¬∃ K:ℝ×ℝ→X,
    ContinuousOn K (unitIntervalSet×ˢ unitIntervalSet) ∧
    (∀ t∈unitIntervalSet,K (0,t)=b ∧ K (1,t)=γ t) ∧
    (∀ s∈unitIntervalSet,K (s,0)=b ∧ K (s,1)=b) ∧
    (∀ p∈unitIntervalSet×ˢ unitIntervalSet,dist (K p) b≤radius)

theorem boundedEssentialLoopImpossible {X Y:Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:X→Y) (b:X) (L:ℝ) (hL:0≤L) (γ:ℝ→X)
    (hγ:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (γ t) (γ u)≤L*|t-u|)
    (h0:γ 0=b) (h1:γ 1=b)
    (hF:∀ t∈unitIntervalSet,∀ u∈unitIntervalSet,dist (F (γ t)) (F (γ u))≤dist (γ t) (γ u))
    (hFc:Continuous F) (hcont:Continuous (F ∘ γ))
    (hK:IsCompact (closedBall b (4*L+1)))
    (hchart:∀ x∈closedBall b (4*L+1),Nonempty (PointInverseChart F x)) :
    ¬essentialInBall b (2*L) γ := by
  obtain ⟨K,hc,he,hb,hd⟩:=compactMetricLoopContraction F b L hL γ hγ h0 h1 hF hFc hcont hK hchart
  intro hess
  exact hess ⟨K,hc,he,hb,fun p hp=>(hd p hp).1⟩

#print axioms compactMetricLoopContraction
#print axioms boundedEssentialLoopImpossible
end
end LuRowlettLogPotential
