import GarrigueColumnPurificationInverse

set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal NNReal InnerProductSpace
open MeasureTheory Filter
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [DecidableEq ι] [Countable ι]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:ι=>ℂ) 2
local notation "P" => Lp K 2 μ
local notation "A" => lp (fun _:ι=>L) 2

theorem purifyCoord_lintegral (f:P) :
    (∑' i:ι,ENNReal.ofReal (‖purifyCoord i f‖^2))=ENNReal.ofReal (‖f‖^2) := by
  have h : (∑' i:ι,∫⁻ x,‖purifyCoord i f x‖ₑ^(2:ℝ) ∂μ)=(∫⁻ x,‖f x‖ₑ^(2:ℝ) ∂μ) := by
    rw [←lintegral_tsum (fun i=>(Lp.memLp (purifyCoord i f)).aestronglyMeasurable.enorm.pow_const _)]
    apply lintegral_congr_ae
    have he:∀ᵐ x ∂μ,∀ i:ι,purifyCoord i f x=f x i := ae_all_iff.mpr fun i=>purifyCoord_ae i f
    filter_upwards [he] with x hx
    simp_rw [hx,ENNReal.rpow_ofNat,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (hilbertColumn_summable (f x)),←hilbertColumn_norm_sq]
  simp_rw [lp_square_lintegral] at h
  simpa only [ENNReal.rpow_ofNat,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)] using h

theorem purifyCoord_summable (f:P) : Summable (fun i:ι=>‖purifyCoord i f‖^2) := by
  let a:ι→ℝ≥0:=fun i=>⟨‖purifyCoord i f‖^2,sq_nonneg _⟩
  have he:(∑' i:ι,(a i:ℝ≥0∞))=ENNReal.ofReal (‖f‖^2) := by
    rw [←purifyCoord_lintegral f]
    congr 1;funext i
    exact ENNReal.coe_nnreal_eq (a i)
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (he.trans_ne ENNReal.ofReal_ne_top))

def extractColumns (f:P) : A := hilbertColumns (fun i=>purifyCoord i f) (purifyCoord_summable f)

theorem purify_extract (f:P) : purifyColumns (extractColumns f)=f := by
  apply purifyCoord_injective
  funext i
  change purifyCoord i (purifyColumns (extractColumns f))=purifyCoord i f
  rw [purifyColumns_coord]
  rfl

theorem extract_purify (a:A) : extractColumns (purifyColumns a)=a := by
  apply lp.ext
  funext i
  exact purifyColumns_coord a i

def physicalColumnPurificationEquiv : A≃ₗᵢ[ℂ] P :=
  LinearIsometryEquiv.ofSurjective purifyColumnsIsometry fun f=>⟨extractColumns f,purify_extract f⟩

#print axioms purifyCoord_lintegral
#print axioms purifyCoord_summable
#print axioms physicalColumnPurificationEquiv
end GarrigueFull
