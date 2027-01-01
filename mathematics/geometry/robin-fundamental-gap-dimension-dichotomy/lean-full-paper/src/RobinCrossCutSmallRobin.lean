import RobinThinSliceScale
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem cross_cut_uniform_form (k : ℕ) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ a (ha0 : 0≤a) (ha : a≤1/10) (β : ℝ),0≤β→β≤B→
      ∀ u : H1 (crossCutRegion k a ha),
        (β*RobinGap.ratio (k+2) a-C*β^2)*‖H1Mass (crossCutRegion k a ha) u‖^2≤
          robinActualQ (crossCutCentered k a ha) β u := by
  let A:=crossCutRegion k 0 (by norm_num)
  obtain ⟨B,C,hB,hC,H⟩:=uniform_transverse_small_beta A (c:=(0:Point (k+2))) (r:=1/2) (R:=(k:ℝ)+2)
    (by norm_num) (by positivity) (fun z hz=>by simpa using cross_cut_outer k 0 hz)
  refine ⟨B,C,hB,hC,?_⟩
  intro a ha0 ha β hβ hβB u
  have hs : (crossCutRegion k a ha).carrier⊆A.carrier := by
    intro y hy
    obtain ⟨h1,h2,h3⟩:=hy
    exact ⟨h1,h2.trans_le (by linarith),h3.trans_le (by linarith)⟩
  have H' := H (crossCutCentered k a ha) rfl hs (cross_cut_inner k ha) β hβ hβB u
  rwa [actual_cross_cut_pressure k ha0 ha] at H'
#print axioms cross_cut_uniform_form
end RobinFull
