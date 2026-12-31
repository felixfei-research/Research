import GarrigueGenericDensityLimit
import GarriguePhysicalColumnDensity

set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open FermionicCompactness
variable {d n:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ]
local notation "Y" => PhysicalConfig d n
local notation "P" => PhysicalPoint d
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "A" => lp (fun _:κ=>L) 2

theorem physicalIntensity_ae_congr (U V:Y→ℝ) (hU:Integrable U volume) (hV:Integrable V volume)
    (h:U=ᵐ[volume]V) : physicalOneBodyIntensity volume U=ᵐ[volume]physicalOneBodyIntensity volume V := by
  have h0:(∫ X,|U X-V X|)=0:=by
    calc
      _ = ∫ X,(0:ℝ) := integral_congr_ae (h.mono fun x hx=>by simp [hx])
      _ = _ := integral_zero _ _
  have hB:=actual_one_body_marginal_L1_difference_bound volume U V hU hV
  change (∫ x,|physicalOneBodyIntensity volume U x-physicalOneBodyIntensity volume V x|)≤((n+1:ℕ):ℝ)*(∫ X,|U X-V X|) at hB
  rw [h0,mul_zero] at hB
  have hEq:=le_antisymm hB (integral_nonneg fun _=>abs_nonneg _)
  have hI (W:Y→ℝ) (hW:Integrable W volume) : Integrable (physicalOneBodyIntensity volume W) volume :=
    (actual_first_marginal_integrable volume W hW).const_mul _
  have hAE:=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _)
    ((hI U hU).sub (hI V hV)).abs).mp hEq
  exact hAE.mono fun _ hx=>sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem Lp_square_integral_real {Z E:Type*} [MeasurableSpace Z] {μ:Measure Z}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f:Lp E 2 μ) :
    (∫ x,‖f x‖^2 ∂μ)=‖f‖^2 := by
  have h:=congrArg ENNReal.toReal (lp_square_lintegral f)
  rw [←integral_toReal ((Lp.memLp f).aestronglyMeasurable.enorm.pow_const _)
    (Eventually.of_forall fun x=>by rw [ENNReal.rpow_ofNat];exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top enorm_ne_top))] at h
  simpa only [ENNReal.rpow_ofNat,ENNReal.toReal_pow,toReal_enorm] using h

theorem Lp_square_diff_integral {Z E:Type*} [MeasurableSpace Z] {μ:Measure Z}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f g:Lp E 2 μ) :
    (∫ x,‖f x-g x‖^2 ∂μ)=‖f-g‖^2 := by
  rw [←Lp_square_integral_real]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply]

theorem physicalColumnDensity_limit (u:ℕ→A) (v:A) (h:Tendsto u atTop (𝓝 v))
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (ha:∀ k,Measurable (a k)) (ha₀:Measurable a₀)
    (haI:∀ k,Integrable (fun x=>(a k x)^2) volume) (haI₀:Integrable (fun x=>a₀ x^2) volume)
    (hAConv:Tendsto (fun k=>∫ x,(a k x-a₀ x)^2) atTop (𝓝 0))
    (hρ:∀ k,physicalOneBodyIntensity volume (columnProbability (u k))=ᵐ[volume] fun x=>a k x^2)
    (M B:ℝ) (hM:∀ k,‖u k‖^2≤M) (hB:∀ k,(∫ x,(a k x)^2)≤B) :
    physicalOneBodyIntensity volume (columnProbability v)=ᵐ[volume] fun x=>a₀ x^2 := by
  let f k:=purifyColumns (u k)
  let g:=purifyColumns v
  have ht:Tendsto f atTop (𝓝 g):=purifyColumnsIsometry.continuous.continuousAt.tendsto.comp h
  have hD:Tendsto (fun k=>∫ X,‖f k X-g X‖^2) atTop (𝓝 0) := by
    simp_rw [Lp_square_diff_integral]
    simpa only [sub_self,norm_zero,zero_pow (by norm_num:2≠0)] using (ht.sub (tendsto_const_nhds (x:=g))).norm.pow 2
  have hI (k:ℕ):Integrable (fun X=>‖f k X‖^2) volume:=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (f k)).aestronglyMeasurable).mp (Lp.memLp (f k))
  have hIg:Integrable (fun X=>‖g X‖^2) volume:=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hEq k:physicalOneBodyIntensity volume (fun X=>‖f k X‖^2)=ᵐ[volume] fun x=>a k x^2 :=
    (physicalIntensity_ae_congr _ _ (hI k) (columnProbability_integrable (u k)) (purifyColumns_probability (u k))).trans (hρ k)
  have hMass k:(∫ X,‖f k X‖^2)≤M:=by rw [Lp_square_integral_real,purifyColumns_norm];exact hM k
  have hLim:=actual_Hilbert_density_limit (fun k=>(f k:Y→K)) g (fun k=>Lp.memLp _) (Lp.memLp g) hD
    a a₀ ha ha₀ haI haI₀ hAConv hEq M B hMass hB
  exact (physicalIntensity_ae_congr _ _ hIg (columnProbability_integrable v) (purifyColumns_probability v)).symm.trans hLim

#print axioms physicalIntensity_ae_congr
#print axioms Lp_square_diff_integral
#print axioms physicalColumnDensity_limit
end GarrigueFull
