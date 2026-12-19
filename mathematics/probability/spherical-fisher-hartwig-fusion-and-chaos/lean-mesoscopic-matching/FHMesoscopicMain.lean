import FHMatchingLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace FHActual
noncomputable section

lemma rapid_separation_error {I : Type*} {f : Filter I} (N : I→ℕ) (b : I→ℝ)
    (hN : Tendsto N f atTop)
    (hb : ∀ᶠ a in f, (Real.log (N a:ℝ))^12 ≤ b a) :
    Tendsto (fun a=>radialError (N a) (b a)) f (𝓝 0) := by
  have hcast : Tendsto (fun a=>(N a:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog := Real.tendsto_log_atTop.comp hcast
  have h0 : ∀ᶠ a in f, 0<Real.log (N a:ℝ) := hlog (eventually_gt_atTop 0)
  have hD := (tendsto_rpow_neg_atTop (y:=2) (by norm_num)).comp hlog
  apply squeeze_zero' ?_ ?_ hD
  · filter_upwards [h0,hb] with a ha hb'
    unfold radialError
    exact div_nonneg (pow_nonneg ha.le _) (Real.rpow_nonneg ((pow_nonneg ha.le _).trans hb') _)
  · filter_upwards [h0,hb] with a ha hb'
    unfold radialError
    let x := Real.log (N a:ℝ)
    have hx : 0<x := ha
    have hPow : ((x^12)^(2/3:ℝ)) = x^8 := by
      rw [← Real.rpow_natCast x 12,← Real.rpow_mul hx.le,← Real.rpow_natCast x 8]
      norm_num
    have hden : (x^8) ≤ (b a)^(2/3:ℝ) := hPow ▸ Real.rpow_le_rpow (by positivity) hb' (by norm_num)
    have ht := div_le_div_of_nonneg_left (show 0≤x^6 by positivity) (show 0<x^8 by positivity) hden
    change x^6/(b a)^(2/3:ℝ) ≤ x^(-2:ℝ)
    refine ht.trans_eq ?_
    rw [Real.rpow_neg hx.le]
    norm_cast
    field_simp [hx.ne']
    <;> ring

def gammaCapA (a : ℝ) (j : ℕ) :=
  (∫ t in Ioi (0:ℝ), (max 1 t)^(-a)*t^j*Real.exp (-t)) / Real.Gamma (j+1)

def gammaCapRatio (a : ℝ) (j : ℕ) :=
  gammaCapA a j/(Real.Gamma (j+1-a)/Real.Gamma (j+1))

/-- The literal cap constant in the manuscript's Eq. (6).
The Euler-gamma and one-charge terms use the manuscript normalization. -/
def exactCapConstant (a : ℝ) (one : ℝ→ℝ) :=
  let m := ⌊a⌋₊
  let β := a-m
  (2*Real.pi)^(-(m:ℝ)/2) * Real.exp (-β*m-(m:ℝ)*((m:ℝ)-1)/2) * one (2*β) *
    (∏ i ∈ Finset.range m,Real.Gamma (i+1)) *
    (∏ j ∈ Finset.range m,gammaCapA a j) *
    ∏' j : ℕ, if m≤j then gammaCapRatio a j else 1

theorem actual_mesoscopic_moment_profile {n : ℕ}
    (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    (prior : SeparatedSpherePrior σ γ ξ) {c : ℝ} (hc : 0<c)
    (hMargin : ∀ ij∈pairSet n, c<2*‖ξ ij.1-ξ ij.2‖)
    (Cα : ℝ) (h : MicroscopicComparison σ Cα γ ξ)
    (b : ℕ→ℝ) (hScale : Tendsto (fun N=>geoScale N (b N)) atTop (𝓝 0))
    (hBig : ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^12≤b N) :
    Tendsto (fun N=>physicalMoment σ γ ξ N (b N)/
      ((N:ℝ)^((totalCharge γ)^2/8)*actualProfile Cα γ ξ (b N))) atTop (𝓝 1) := by
  have hLog : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop atTop := by
    have hPow : Tendsto (fun N : ℕ=> (Real.log (N:ℝ))^12) atTop atTop :=
      (tendsto_pow_atTop (n:=12) (by decide)).comp hLog
    exact tendsto_atTop_mono' atTop hBig hPow
  have hb0 : ∀ᶠ N : ℕ in atTop, 0<b N := hb (eventually_gt_atTop 0)
  have hSep := physical_separated_log_limit σ γ ξ hξ prior hc hMargin atTop id b
    tendsto_id hb0 hScale (rapid_separation_error id b tendsto_id hBig)
  have hProfile := (actual_profile_matching_limit σ γ ξ hξ prior hc hMargin Cα h).comp hb
  have hcpos : 0<matchingConstant γ ξ prior.C₁ := by
    rw [← matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos]
    positivity
  have hM : Tendsto (fun N => (physicalMoment σ γ ξ N (b N)/(N:ℝ)^((totalCharge γ)^2/8)) *
      b N^(pairTotal γ)) atTop (𝓝 (matchingConstant γ ξ prior.C₁)) := by
    have hL := Real.continuous_exp.continuousAt.tendsto.comp hSep
    rw [matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos] at hL
    refine hL.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),hb0] with N hN hBN
    change Real.exp (physicalLogScaled σ γ ξ N (b N))=_
    unfold physicalLogScaled physicalLogNormalized
    rw [Real.exp_add,Real.exp_sub,Real.exp_log (prior.physicalPos N (b N) hN hBN),
      Real.rpow_def_of_pos (by exact_mod_cast hN : 0<(N:ℝ)),Real.rpow_def_of_pos hBN]
    ring
  have hDiff := hM.div hProfile hcpos.ne'
  rw [div_self hcpos.ne'] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hb0] with N hN hBN
  have hx : 0<(N:ℝ)^((totalCharge γ)^2/8) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hy : 0<actualProfile Cα γ ξ (b N) := profile_positive h hBN
  have hz : 0<b N^(pairTotal γ) := Real.rpow_pos_of_pos hBN _
  change ((physicalMoment σ γ ξ N (b N)/(N:ℝ)^((totalCharge γ)^2/8))*b N^(pairTotal γ)) /
      (actualProfile Cα γ ξ (b N)*b N^(pairTotal γ))=_
  field_simp [hx.ne',hy.ne',hz.ne']

theorem printed_eq3_and_mesoscopic_eq1 {n : ℕ}
    (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    (prior : SeparatedSpherePrior σ γ ξ) {c : ℝ} (hc : 0<c)
    (hMargin : ∀ ij∈pairSet n, c<2*‖ξ ij.1-ξ ij.2‖)
    (one : ℝ→ℝ) (h : MicroscopicComparison σ (exactCapConstant (totalCharge γ/2) one) γ ξ) :
    (Tendsto (fun b => actualProfile (exactCapConstant (totalCharge γ/2) one) γ ξ b /
      (b^(-pairTotal γ)*matchingConstant γ ξ prior.C₁)) atTop (𝓝 1)) ∧
    (∀ b : ℕ→ℝ, Tendsto (fun N=>geoScale N (b N)) atTop (𝓝 0) →
      (∀ᶠ N : ℕ in atTop,(Real.log (N:ℝ))^12≤b N) →
      Tendsto (fun N=>physicalMoment σ γ ξ N (b N)/
        ((N:ℝ)^((totalCharge γ)^2/8)*actualProfile (exactCapConstant (totalCharge γ/2) one) γ ξ (b N)))
        atTop (𝓝 1)) :=
  ⟨actual_profile_eq3_ratio σ γ ξ hξ prior hc hMargin _ h,
    fun b hs hb=>actual_mesoscopic_moment_profile σ γ ξ hξ prior hc hMargin _ h b hs hb⟩
end
end FHActual
