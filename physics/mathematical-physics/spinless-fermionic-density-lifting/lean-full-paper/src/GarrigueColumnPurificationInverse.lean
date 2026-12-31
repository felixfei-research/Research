import GarrigueColumnPurification

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter
namespace GarrigueFull
variable {X ι:Type*} [MeasurableSpace X] {μ:Measure X} [DecidableEq ι] [Countable ι]
local notation "L" => Lp ℂ 2 μ
local notation "K" => lp (fun _:ι=>ℂ) 2
local notation "P" => Lp K 2 μ
local notation "A" => lp (fun _:ι=>L) 2

theorem purifyColumns_probability (a:A) : (fun x=>‖purifyColumns a x‖^2)=ᵐ[μ] columnProbability a := by
  have h:∀ᵐ x ∂μ,∀ i:ι,a i x=purifyColumns a x i :=
    ae_all_iff.mpr fun i=>by
      simpa only [purifyColumns_coord] using purifyCoord_ae i (purifyColumns a)
  filter_upwards [h,columnProbability_ae_tsum a] with x hx he
  rw [he,hilbertColumn_norm_sq]
  exact tsum_congr fun i=>by rw [hx]

theorem purifyColumns_norm (a:A) : ‖purifyColumns a‖=‖a‖ := by
  have h : (∫⁻ x,‖purifyColumns a x‖ₑ^(2:ℝ) ∂μ)=(∫⁻ x,∑' i,‖a i x‖ₑ^(2:ℝ) ∂μ) := by
    apply lintegral_congr_ae
    filter_upwards [purifyColumns_probability a,columnProbability_ae_finite a] with x hp hf
    rw [←ofReal_norm_eq_enorm,ENNReal.rpow_ofNat,←ENNReal.ofReal_pow (norm_nonneg _),hp]
    exact ENNReal.ofReal_toReal hf
  rw [lp_square_lintegral,columnProbability_lintegral,ENNReal.rpow_ofNat,
    ←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)] at h
  have hs:‖purifyColumns a‖^2=‖a‖^2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h
  nlinarith only [hs,norm_nonneg (purifyColumns a),norm_nonneg a]

theorem purifyCoord_injective : Function.Injective (fun f:P=>fun i:ι=>purifyCoord i f) := by
  intro f g h
  have he:∀ᵐ x ∂μ,∀ i:ι,f x i=g x i :=
    ae_all_iff.mpr fun i=>by
      have hi : purifyCoord i f=purifyCoord i g := congrArg (fun a:ι→L=>a i) h
      have hf := (purifyCoord_ae i f).symm
      rw [hi] at hf
      exact hf.trans (purifyCoord_ae i g)
  apply Lp.ext
  filter_upwards [he] with x hx
  exact lp.ext (funext hx)

theorem purifyColumns_add (a b:A) : purifyColumns (a+b)=purifyColumns a+purifyColumns b := by
  apply purifyCoord_injective
  funext i
  simp [purifyColumns_coord,lp.coeFn_add,Pi.add_apply]

theorem purifyColumns_smul (c:ℂ) (a:A) : purifyColumns (c•a)=c•purifyColumns a := by
  apply purifyCoord_injective
  funext i
  simp [purifyColumns_coord,lp.coeFn_smul,Pi.smul_apply]

def purifyColumnsIsometry : A→ₗᵢ[ℂ] P where
  toFun:=purifyColumns
  map_add':=purifyColumns_add
  map_smul':=purifyColumns_smul
  norm_map':=purifyColumns_norm

#print axioms purifyColumns_probability
#print axioms purifyColumns_norm
#print axioms purifyCoord_injective
#print axioms purifyColumnsIsometry
end GarrigueFull
