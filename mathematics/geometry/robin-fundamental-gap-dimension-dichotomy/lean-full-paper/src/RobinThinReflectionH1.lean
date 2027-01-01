import RobinThinReflectionGraph
import RobinThinReflectionSurface
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem thin_reflect_smooth_graph (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {f : Point (k+3)→ℝ} (hf : ContDiff ℝ 1 f) :
    thinReflectGraph k D ε hD hε (regionJet (thinPhysicalRegion k D ε hD hε) f hf)=
      regionJet (thinPhysicalRegion k D ε hD hε) (f∘thinPhysicalReflection k) (hf.comp (thinReflectionCLM k).contDiff) := by
  let K:=thinPhysicalRegion k D ε hD hε
  let g:=f∘thinPhysicalReflection k
  have hg : ContDiff ℝ 1 g:=hf.comp (thinReflectionCLM k).contDiff
  have hm:=thin_reflection_bulk k D ε hD hε
  apply bulkGraph_ext
  · rw [thin_reflect_mass_map]
    apply Lp.ext
    filter_upwards [thin_reflect_pull_ae k hD hε (massMap K.carrier (regionJet K f hf)),
      hm.quasiMeasurePreserving.ae_eq_comp (H1_smooth_mass_ae K f hf),H1_smooth_mass_ae K g hg] with z h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  · intro i
    rw [thin_reflect_partial_map]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (thinReflectSign k i) (thinReflectPull k D ε hD hε (partialMap K.carrier i (regionJet K f hf))),
      thin_reflect_pull_ae k hD hε (partialMap K.carrier i (regionJet K f hf)),
      hm.quasiMeasurePreserving.ae_eq_comp (H1_smooth_partial_ae K f hf i),H1_smooth_partial_ae K g hg i] with z h1 h2 h3 h4
    rw [h1,Pi.smul_apply,smul_eq_mul,h2]
    change partialMap K.carrier i (regionJet K f hf) (thinPhysicalReflection k z)=bulkPartial i f (thinPhysicalReflection k z) at h3
    change partialMap K.carrier i (regionJet K g hg) z=bulkPartial i g z at h4
    change thinReflectSign k i*partialMap K.carrier i (regionJet K f hf) (thinPhysicalReflection k z)=partialMap K.carrier i (regionJet K g hg) z
    rw [h3,h4,thin_reflect_partial k hf z i]
theorem thin_reflect_H1_mem (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    thinReflectGraph k D ε hD hε u.val∈H1 (thinPhysicalRegion k D ε hD hε) := by
  let K:=thinPhysicalRegion k D ε hD hε
  let T:=thinReflectGraph k D ε hD hε
  have hSub : MapsTo T (smoothCore K : Set (BulkGraph K.carrier)) (closure (smoothCore K : Set (BulkGraph K.carrier))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    rw [thin_reflect_smooth_graph k hD hε hf]
    exact subset_closure ⟨_,_,rfl⟩
  exact closed_transfer (smoothCore K : Set (BulkGraph K.carrier)) (smoothCore K : Set (BulkGraph K.carrier)) T T.continuous hSub u.property
def thinReflectH1 (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    H1 (thinPhysicalRegion k D ε hD hε)→L[ℝ]H1 (thinPhysicalRegion k D ε hD hε) :=
  ((thinReflectGraph k D ε hD hε).comp (H1 (thinPhysicalRegion k D ε hD hε)).subtypeL).codRestrict _ (thin_reflect_H1_mem k hD hε)
theorem thin_reflect_H1_smooth (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {f : Point (k+3)→ℝ} (hf : ContDiff ℝ 1 f) :
    thinReflectH1 k D ε hD hε (H1SmoothValue _ f hf)=H1SmoothValue _ (f∘thinPhysicalReflection k) (hf.comp (thinReflectionCLM k).contDiff) :=
  Subtype.ext (thin_reflect_smooth_graph k hD hε hf)
theorem thin_reflect_H1_mass (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) :
    H1Mass _ (thinReflectH1 k D ε hD hε u)=thinReflectPull k D ε hD hε (H1Mass _ u) := rfl
theorem thin_reflect_H1_partial (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) (i : Fin (k+3)) :
    partialMap _ i (thinReflectH1 k D ε hD hε u).val=thinReflectSign k i•thinReflectPull k D ε hD hε (partialMap _ i u.val) := rfl
#print axioms thin_reflect_smooth_graph
#print axioms thin_reflect_H1_mem
#print axioms thin_reflect_H1_smooth
#print axioms thin_reflect_H1_mass
#print axioms thin_reflect_H1_partial
end RobinFull
