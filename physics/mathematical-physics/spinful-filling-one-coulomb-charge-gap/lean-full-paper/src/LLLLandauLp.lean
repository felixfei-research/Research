import LLLLandauSmoothForm
import Mathlib.MeasureTheory.Function.L2Space
namespace LLLCharge
noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal InnerProductSpace

abbrev LandauL2 (L : ℝ) := Lp ℂ 2 (landauSquareMeasure L)

theorem landau_square_memLp {f : ℝ × ℝ → ℂ} (hf : Continuous f) (L : ℝ) :
    MemLp f 2 (landauSquareMeasure L) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L)).bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  unfold landauSquareMeasure landauLineMeasure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  apply hC
  exact mem_image_of_mem _ ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩

def landauToLp (L : ℝ) (f : ℝ × ℝ → ℂ) : LandauL2 L := by
  classical
  exact if hf : MemLp f 2 (landauSquareMeasure L) then hf.toLp f else 0

theorem landau_ToLp_ae {L : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (landauSquareMeasure L)) : landauToLp L f =ᵐ[landauSquareMeasure L] f := by
  rw [landauToLp,dif_pos hf]
  exact hf.coeFn_toLp

theorem landau_Lp_square {L : ℝ} (f : LandauL2 L) :
    ‖f‖^2 = ∫ p, ‖f p‖^2 ∂landauSquareMeasure L := by
  have E : (⟪f,f⟫_ℂ) = (‖f‖^2:ℝ) := by
    push_cast
    exact inner_self_eq_norm_sq_to_K f
  rw [MeasureTheory.L2.inner_def] at E
  simp only [inner_self_eq_norm_sq_to_K] at E
  have E' : (∫ p, ((‖f p‖^2:ℝ):ℂ) ∂landauSquareMeasure L) = ((‖f‖^2:ℝ):ℂ) := by
    push_cast
    simpa only [Complex.ofReal_pow] using E
  rw [integral_complex_ofReal] at E'
  exact Complex.ofReal_injective E'.symm

theorem landau_ToLp_square {L : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (landauSquareMeasure L)) :
    ‖landauToLp L f‖^2 = ∫ p, ‖f p‖^2 ∂landauSquareMeasure L := by
  rw [landau_Lp_square]
  exact integral_congr_ae ((landau_ToLp_ae hf).mono fun p h=>by simp only [h])

theorem landau_ToLp_add {L : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (landauSquareMeasure L)) (hg : MemLp g 2 (landauSquareMeasure L)) :
    landauToLp L (f+g) = landauToLp L f + landauToLp L g := by
  unfold landauToLp
  rw [dif_pos (hf.add hg),dif_pos hf,dif_pos hg,MemLp.toLp_add]

theorem landau_ToLp_smul {L : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (landauSquareMeasure L)) (c : ℂ) :
    landauToLp L (c • f) = c • landauToLp L f := by
  unfold landauToLp
  rw [dif_pos (hf.const_smul c),dif_pos hf,MemLp.toLp_const_smul]

#print axioms landau_square_memLp
#print axioms landau_Lp_square
#print axioms landau_ToLp_add
#print axioms landau_ToLp_smul
end
end LLLCharge
