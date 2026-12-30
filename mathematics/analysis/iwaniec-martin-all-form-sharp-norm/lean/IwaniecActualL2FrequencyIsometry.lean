import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Tactic
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace IwaniecMartin
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "H" => Lp E 2 μ
variable (A : X→E→L[ℂ]E) (hA : AEStronglyMeasurable A μ)
  (hN : ∀ᵐ x ∂μ,∀ v:E,‖A x v‖=‖v‖)
include hA hN

theorem actual_frequency_memLp (f : H) : MemLp (fun x=>A x (f x)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x=>A x (f x)) μ := by
    have hc : Continuous (fun p : (E→L[ℂ]E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  apply (Lp.memLp f).congr_norm hm
  filter_upwards [hN] with x hx
  exact (hx (f x)).symm

def actualFrequencyL2Map (f : H) : H := (actual_frequency_memLp A hA hN f).toLp (fun x=>A x (f x))

theorem actual_frequency_L2Map_ae (f : H) : actualFrequencyL2Map A hA hN f=ᵐ[μ] (fun x=>A x (f x)) :=
  (actual_frequency_memLp A hA hN f).coeFn_toLp

def actualFrequencyL2Isometry : H→ₗᵢ[ℂ] H where
  toFun := actualFrequencyL2Map A hA hN
  map_add' f g := by
    apply Lp.ext
    filter_upwards [actual_frequency_L2Map_ae A hA hN (f+g),actual_frequency_L2Map_ae A hA hN f,
      actual_frequency_L2Map_ae A hA hN g,Lp.coeFn_add f g,
      Lp.coeFn_add (actualFrequencyL2Map A hA hN f) (actualFrequencyL2Map A hA hN g)] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5
    rw [h1,h4,h5,h2,h3,map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [actual_frequency_L2Map_ae A hA hN (c•f),actual_frequency_L2Map_ae A hA hN f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (actualFrequencyL2Map A hA hN f)] with x h1 h2 h3 h4
    simp only [Pi.smul_apply] at h3 h4
    rw [RingHom.id_apply,h1,h3,h4,h2,map_smul]
  norm_map' f := by
    change ‖actualFrequencyL2Map A hA hN f‖=‖f‖
    rw [actualFrequencyL2Map,Lp.norm_toLp,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [hN] with x hx
    exact hx (f x)

theorem actual_frequency_L2_involution (hI : ∀ᵐ x ∂μ,∀ v:E,A x (A x v)=v) (f : H) :
    actualFrequencyL2Isometry A hA hN (actualFrequencyL2Isometry A hA hN f)=f := by
  apply Lp.ext
  change actualFrequencyL2Map A hA hN (actualFrequencyL2Map A hA hN f)=ᵐ[μ] f
  filter_upwards [actual_frequency_L2Map_ae A hA hN (actualFrequencyL2Map A hA hN f),
    actual_frequency_L2Map_ae A hA hN f,hI] with x h1 h2 hi
  rw [h1,h2,hi]

def actualFrequencyL2Equiv (hI : ∀ᵐ x ∂μ,∀ v:E,A x (A x v)=v) : H≃ₗᵢ[ℂ]H :=
  LinearIsometryEquiv.ofSurjective (actualFrequencyL2Isometry A hA hN) (fun f=>⟨_,actual_frequency_L2_involution A hA hN hI f⟩)

#print axioms IwaniecMartin.actual_frequency_memLp
#print axioms IwaniecMartin.actual_frequency_L2Map_ae
#print axioms IwaniecMartin.actualFrequencyL2Isometry
#print axioms IwaniecMartin.actual_frequency_L2_involution
#print axioms IwaniecMartin.actualFrequencyL2Equiv
end IwaniecMartin
