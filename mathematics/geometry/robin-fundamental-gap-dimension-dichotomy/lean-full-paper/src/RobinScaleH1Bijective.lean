import RobinScaleGraphClosedRange
import RobinDenseTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_H1_antilip (K : Region dim) (a : ℝ) (ha : 0<a) :
    AntilipschitzWith ⟨(Real.sqrt (min (a^dim) (a^dim*a⁻¹^2)))⁻¹,by positivity⟩ (scaleH1 K a ha) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  exact (scale_graph_antilip K a ha).le_mul_dist x.val y.val

theorem H1_smooth_congr (D : Region dim) {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (he : f=g) : H1SmoothValue D f hf=H1SmoothValue D g hg := by
  subst g
  rfl

theorem scale_H1_smooth_surj (K : Region dim) (a : ℝ) (ha : 0<a)
    (g : Point dim→ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ u : H1 K,scaleH1 K a ha u=H1SmoothValue (scaledRegion K a ha) g hg := by
  let f := fun z : Point dim=>g (a•z)
  have hf : ContDiff ℝ 1 f := hg.comp (by fun_prop)
  refine ⟨H1SmoothValue K f hf,?_⟩
  have H := scale_H1_smooth K a ha hf
  have he : scaleSmoothFun a f=g := by
    funext z
    change g (a•(a⁻¹•z))=g z
    rw [smul_inv_smul₀ ha.ne']
  exact H.trans (H1_smooth_congr (scaledRegion K a ha) (scale_smooth_contDiff a hf) hg he)

theorem scale_H1_bijective (K : Region dim) (a : ℝ) (ha : 0<a) : Function.Bijective (scaleH1 K a ha) := by
  have hA := scale_H1_antilip K a ha
  refine ⟨hA.injective,?_⟩
  have hc : IsClosed (range (scaleH1 K a ha)) := hA.isClosed_range (scaleH1 K a ha).uniformContinuous
  intro u
  obtain ⟨f,hf,h⟩:=H1_smooth_dense_sequence (scaledRegion K a ha) u
  have H (n : ℕ) : H1SmoothValue (scaledRegion K a ha) (f n) (hf n) ∈ range (scaleH1 K a ha) :=
    scale_H1_smooth_surj K a ha (f n) (hf n)
  exact hc.mem_of_tendsto h (Eventually.of_forall H)
#print axioms scale_H1_antilip
#print axioms scale_H1_smooth_surj
#print axioms scale_H1_bijective
end RobinFull
