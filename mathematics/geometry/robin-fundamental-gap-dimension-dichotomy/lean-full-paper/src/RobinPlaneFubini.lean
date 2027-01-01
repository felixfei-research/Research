import RobinPlaneZeroIntegral
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
set_option maxHeartbeats 600000
def planarSliceIntegral (K : Region 2) (F : Point 2→ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, planarZeroFunc K F (x,y)

theorem planar_slice_integrable (K : Region 2) {F : Point 2→ℝ} (hF : Integrable F (BulkMeasure K.carrier)) :
    Integrable (planarSliceIntegral K F) volume :=
  (planar_zero_func_integrable K hF).integral_prod_left

theorem planar_slice_test (K : Region 2) {F : Point 2→ℝ} (hF : Integrable F (BulkMeasure K.carrier))
    (g : ℝ→ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x,|g x|≤C) :
    (∫ z,g (z 0)*F z ∂BulkMeasure K.carrier)=∫ x,g x*planarSliceIntegral K F x := by
  have hI : Integrable (fun z=>g (z 0)*F z) (BulkMeasure K.carrier) :=
    hF.bdd_mul (hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).measurable).aestronglyMeasurable ⟨C,fun z=>hC (z 0)⟩
  have hP := planar_zero_func_integrable K hI
  rw [←planar_zero_func_integral K (fun z=>g (z 0)*F z)]
  change (∫ z,planarZeroFunc K (fun z=>g (z 0)*F z) z ∂(volume:Measure ℝ).prod volume)=_
  rw [integral_prod _ hP]
  apply integral_congr_ae
  filter_upwards with x
  have he : (fun y : ℝ=>planarZeroFunc K (fun z=>g (z 0)*F z) (x,y))=
      (fun y : ℝ=>g x*planarZeroFunc K F (x,y)) := funext (fun y=>planar_zero_func_fst_mul K F g (x,y))
  rw [he,integral_const_mul]
  rfl
#print axioms planar_slice_integrable
#print axioms planar_slice_test
end RobinFull
