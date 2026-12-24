import LiebActualOptionalCanonicalHarriman
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Assemble the actual countable determinant components as an
honest Mathlib real Hilbert ℓ² field. Pointwise square summability
follows from integrated energies; finite coordinate heads are
measurable and converge, with the exact integrated norm identity. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
local notation "H" => (lp (fun _ : ℕ=>ℝ) 2)

def actualSequenceHilbert (v : ℕ→ℝ) : H := by
  classical
  exact if h : Summable (fun k=>(v k)^2) then
    ⟨v,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h)⟩
  else 0

theorem actual_sequence_Hilbert_apply (v : ℕ→ℝ) (h : Summable (fun k=>(v k)^2)) (k : ℕ) :
    actualSequenceHilbert v k=v k := by
  rw [actualSequenceHilbert,dif_pos h]

theorem actual_sequence_Hilbert_norm_sq (v : ℕ→ℝ) (h : Summable (fun k=>(v k)^2)) :
    ‖actualSequenceHilbert v‖^2=∑' k,(v k)^2 := by
  have he := lp.norm_rpow_eq_tsum (E:=fun _ : ℕ=>ℝ) (p:=2) (by norm_num) (actualSequenceHilbert v)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_sequence_Hilbert_apply v h,Real.norm_eq_abs,sq_abs] using he

theorem actual_sequence_Hilbert_norm (v : ℕ→ℝ) (h : Summable (fun k=>(v k)^2)) :
    ‖actualSequenceHilbert v‖=Real.sqrt (∑' k,(v k)^2) := by
  rw [←actual_sequence_Hilbert_norm_sq v h,Real.sqrt_sq (norm_nonneg _)]

theorem actual_sequence_Hilbert_inner_direction (v w : ℕ→ℝ)
    (hv : Summable (fun k=>(v k)^2)) (hw : Summable (fun k=>(w k)^2)) :
    inner ℝ (actualHilbertDirection (actualSequenceHilbert v)) (actualSequenceHilbert w)=
      (∑' k,v k*w k)/Real.sqrt (∑' k,(v k)^2) := by
  rw [actualHilbertDirection,real_inner_smul_left,actual_sequence_Hilbert_norm v hv,lp.inner_eq_tsum]
  simp_rw [actual_sequence_Hilbert_apply v hv,actual_sequence_Hilbert_apply w hw,RCLike.inner_apply',RCLike.conj_to_real]
  ring

variable {Q : Type*} [MeasurableSpace Q]
def actualCountableHilbert (v : ℕ→Q→ℝ) (x : Q) : H :=
  actualSequenceHilbert (fun k=>v k x)

theorem actual_countable_Hilbert_field (μ : Measure Q) (v : ℕ→Q→ℝ)
    (hm : ∀ k,Measurable (v k))
    (hI : ∀ k,Integrable (fun x=>(v k x)^2) μ)
    (hS : Summable (fun k=>∫ x,(v k x)^2 ∂μ)) :
    MemLp (actualCountableHilbert v) 2 μ ∧
      (∀ᵐ x ∂μ,∀ k,actualCountableHilbert v x k=v k x) ∧
      (∫ x,‖actualCountableHilbert v x‖^2 ∂μ)=∑' k,∫ x,(v k x)^2 ∂μ := by
  obtain ⟨hAe,hInt,hEq⟩ := actual_countable_square_summable_ae μ v hI hS
  have hLimit : ∀ᵐ x ∂μ,Tendsto
      (fun n=>∑ k∈Finset.range n,(lp.single 2 k (v k x):H)) atTop (𝓝 (actualCountableHilbert v x)) := by
    filter_upwards [hAe] with x hx
    have hh := (lp.hasSum_single (p:=2) (by norm_num) (actualCountableHilbert v x)).tendsto_sum_nat
    simp_rw [actualCountableHilbert,actual_sequence_Hilbert_apply _ hx] at hh
    exact hh
  have hHead (n : ℕ) : AEStronglyMeasurable
      (fun x=>∑ k∈Finset.range n,(lp.single 2 k (v k x):H)) μ := by
    have hA (k : ℕ) : AEStronglyMeasurable (fun x=>(lp.single 2 k (v k x):H)) μ :=
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ=>ℝ) 2 k).continuous.comp_aestronglyMeasurable (hm k).aestronglyMeasurable
    have hs := Finset.aestronglyMeasurable_sum (Finset.range n) (fun k _=>hA k)
    have he : (∑ k∈Finset.range n,fun x=> (lp.single 2 k (v k x):H))=
        (fun x=>∑ k∈Finset.range n,(lp.single 2 k (v k x):H)) := by
      funext x
      rw [Finset.sum_apply]
    rw [he] at hs
    exact hs
  have hvM := aestronglyMeasurable_of_tendsto_ae atTop hHead hLimit
  have hNorm : (fun x=>‖actualCountableHilbert v x‖^2)=ᵐ[μ] fun x=>∑' k,(v k x)^2 := by
    filter_upwards [hAe] with x hx
    exact actual_sequence_Hilbert_norm_sq _ hx
  have hNI : Integrable (fun x=>‖actualCountableHilbert v x‖^2) μ := hInt.congr hNorm.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hvM).mpr hNI,?_,(integral_congr_ae hNorm).trans hEq⟩
  filter_upwards [hAe] with x hx k
  exact actual_sequence_Hilbert_apply _ hx k

#print axioms actual_sequence_Hilbert_apply
#print axioms actual_sequence_Hilbert_norm_sq
#print axioms actual_sequence_Hilbert_norm
#print axioms actual_sequence_Hilbert_inner_direction
#print axioms actual_countable_Hilbert_field
end LiebFiniteSpinSewing
