import RobinThinReflectionMassAE
import RobinScaleH1Bijective
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 500000
theorem thin_reflect_H1_involutive (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    thinReflectH1 k D ε hD hε (thinReflectH1 k D ε hD hε u)=u := by
  let K:=thinPhysicalRegion k D ε hD hε
  let T:=thinReflectH1 k D ε hD hε
  obtain ⟨f,hf,hlim⟩:=H1_smooth_dense_sequence K u
  have H1 := T.continuous.continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp hlim)
  have he (n : ℕ) : T (T (H1SmoothValue K (f n) (hf n)))=H1SmoothValue K (f n) (hf n) := by
    change thinReflectH1 k D ε hD hε (thinReflectH1 k D ε hD hε (H1SmoothValue K (f n) (hf n)))=_
    have hg : ContDiff ℝ 1 (f n ∘ thinPhysicalReflection k):=(hf n).comp (thinReflectionCLM k).contDiff
    rw [thin_reflect_H1_smooth k hD hε (hf n),thin_reflect_H1_smooth k hD hε hg]
    apply H1_smooth_congr
    funext z
    simp only [Function.comp_apply,thin_reflection_involutive]
  exact tendsto_nhds_unique H1 (hlim.congr (fun n=>(he n).symm))
#print axioms thin_reflect_H1_involutive
end RobinFull
