import GarrigueEuclideanGraphMap
import GarrigueComplexIntegralNorm
import GarrigueComplexGraphKinetic

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

def physicalGridSets (s o:ℝ) (m:ℕ) (j:Fin (Fintype.card (BoxIndex d N m))) : Set Y :=
  configurationBox o s ((Fintype.equivFin (BoxIndex d N m)).symm j)

theorem physicalGridSets_measurable (s o:ℝ) (m:ℕ) (j:Fin (Fintype.card (BoxIndex d N m))) :
    MeasurableSet (physicalGridSets s o m j) := configurationBox_measurableSet _ _ _

theorem physicalGridSets_finite {s:ℝ} (hs:0<s) (o:ℝ) (m:ℕ)
    (j:Fin (Fintype.card (BoxIndex d N m))) : volume (physicalGridSets s o m j)≠⊤ := by
  unfold physicalGridSets
  rw [configurationBox_volume o hs]
  exact ENNReal.ofReal_ne_top

def physicalGridSubspace {s:ℝ} (hs:0<s) (o:ℝ) (m:ℕ) : Submodule ℂ L :=
  complexCellSpan (physicalGridSets s o m) (physicalGridSets_measurable s o m) (physicalGridSets_finite hs o m)

instance {s:ℝ} (hs:0<s) (o:ℝ) (m:ℕ) : FiniteDimensional ℂ (physicalGridSubspace (d:=d) (N:=N) hs o m) :=
  inferInstanceAs (FiniteDimensional ℂ (complexCellSpan _ _ _))

theorem physicalGrid_projection_error {Ω:Set X} (z:V Ω) {s:ℝ} (hs:0<s) (o:ℝ) (m:ℕ) :
    ‖euclideanFermionValueCLM Ω z-(physicalGridSubspace hs o m).starProjection (euclideanFermionValueCLM Ω z)‖^2≤
      (∫ y in (⋃ j,physicalGridSets s o m j)ᶜ,‖euclideanFermionValue z y‖^2)+
      (2:ℝ)^(Fintype.card I)*(Fintype.card I:ℝ)*s^2*∑ i:I,‖complexFermionJetMap Ω i z‖^2 := by
  let u := euclideanFermionValue z
  let g := euclideanFermionJet z
  have hu := euclideanFermionValue_memLp z
  have hg i := euclideanFermionJet_memLp z i
  have hur := hu.continuousLinearMap_comp Complex.reCLM
  have hui := hu.continuousLinearMap_comp Complex.imCLM
  have hgr i := (hg i).continuousLinearMap_comp Complex.reCLM
  have hgi i := (hg i).continuousLinearMap_comp Complex.imCLM
  have hUM : Measurable u := (Lp.stronglyMeasurable (complexFermionValueMap Ω z)).measurable.comp physicalEuclideanCLE.symm.continuous.measurable
  have hGM i : Measurable (g i) := (Lp.stronglyMeasurable (complexFermionJetMap Ω i z)).measurable.comp physicalEuclideanCLE.symm.continuous.measurable
  have hR := concreteGrid_error_of_actualWeak hs o m (fun y=>(u y).re)
    (Complex.continuous_re.measurable.comp hUM) ((memLp_two_iff_integrable_sq hur.aestronglyMeasurable).mp hur)
    (fun i y=>(g i y).re) (fun i=>⟨Complex.continuous_re.measurable.comp (hGM i),
      (memLp_two_iff_integrable_sq (hgr i).aestronglyMeasurable).mp (hgr i),(physical_fermion_complex_weak z i).1⟩)
  have hI := concreteGrid_error_of_actualWeak hs o m (fun y=>(u y).im)
    (Complex.continuous_im.measurable.comp hUM) ((memLp_two_iff_integrable_sq hui.aestronglyMeasurable).mp hui)
    (fun i y=>(g i y).im) (fun i=>⟨Complex.continuous_im.measurable.comp (hGM i),
      (memLp_two_iff_integrable_sq (hgi i).aestronglyMeasurable).mp (hgi i),(physical_fermion_complex_weak z i).2⟩)
  dsimp only at hR hI
  have hP := complexCellProjection_error (physicalGridSets s o m) (physicalGridSets_measurable s o m)
    (physicalGridSets_finite hs o m) u hu
  rw [euclideanFermionValueCLM_eq]
  refine hP.trans ((add_le_add hR hI).trans_eq ?_)
  have hUadd := complex_integral_re_im_sq_add (μ:=(volume:Measure Y).restrict (⋃ j,physicalGridSets s o m j)ᶜ) u (hu.restrict _)
  have hGadd : (∑ i:I,∫ y,(g i y).re^2)+(∑ i:I,∫ y,(g i y).im^2)=∑ i:I,‖complexFermionJetMap Ω i z‖^2 :=
    (complex_sum_integral_re_im_sq_add (μ:=volume) g hg).trans
      (Finset.sum_congr rfl fun i _=>euclideanFermionJet_integral (N:=N) (d:=d) z i)
  let c : ℝ := (2:ℝ)^(Fintype.card I)*(Fintype.card I:ℝ)*s^2
  change ((∫ y in (⋃ j,physicalGridSets s o m j)ᶜ,(u y).re^2)+c*(∑ i:I,∫ y,(g i y).re^2))+
    ((∫ y in (⋃ j,physicalGridSets s o m j)ᶜ,(u y).im^2)+c*(∑ i:I,∫ y,(g i y).im^2))=
      (∫ y in (⋃ j,physicalGridSets s o m j)ᶜ,‖u y‖^2)+c*(∑ i:I,‖complexFermionJetMap Ω i z‖^2)
  rw [←hGadd,←hUadd]
  ring

#print axioms physicalGrid_projection_error
end GarrigueFull
