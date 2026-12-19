import FHPhysicalMoment
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace FHActual
noncomputable section

def klError (N : ℕ) (ℓ : ℝ) := (Real.log (N:ℝ))^6/((N:ℝ)*ℓ^2)^(1/3:ℝ)
def radialError (N : ℕ) (b : ℝ) := (Real.log (N:ℝ))^6/b^(2/3:ℝ)

lemma kl_error_reduction {N : ℕ} (hN : 0<N) {b c : ℝ} (hb : 0<b) (hc : 0<c) :
    klError N (c*geoScale N b)=radialError N b/(c^(2/3:ℝ)) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hS : Real.sqrt (N:ℝ)≠0 := (Real.sqrt_pos.2 hN').ne'
  have hQ : (N:ℝ)*(c*geoScale N b)^2=(c*b)^2 := by
    unfold geoScale
    rw [← mul_div_assoc, div_pow, Real.sq_sqrt hN'.le]
    field_simp
  unfold klError radialError
  have he : (((c*b)^2)^((1/3):ℝ))=(c*b)^(2/3:ℝ) := by
    rw [← Real.rpow_natCast (c*b) 2,← Real.rpow_mul (mul_nonneg hc.le hb.le)]
    norm_num
  rw [hQ,he,Real.mul_rpow hc.le hb.le]
  ring

structure SeparatedSpherePrior {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) where
  C₁ : Fin n→ℝ
  onePos : ∀ i, 0<C₁ i
  oneCharge : ∀ i, Tendsto (fun N : ℕ =>
    Real.log (physicalOneMoment σ (γ i) N) - (γ i)^2/8*Real.log (N:ℝ)) atTop (𝓝 (Real.log (C₁ i)))
  errorConstant : ℝ
  errorRadius : ℝ
  errorRadiusPos : 0<errorRadius
  separated : ∀ N b ℓ, 2≤N → 0<b → 0<ℓ → ℓ≤1 →
    (∀ ij ∈ pairSet n, ℓ<actualChord ξ N b ij) → klError N ℓ≤errorRadius →
    |separatedLogError σ γ ξ N b|≤errorConstant*klError N ℓ
  physicalPos : ∀ N b, 0<N → 0<b → 0<physicalMoment σ γ ξ N b

def matchingLogCoefficient {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (C₁ : Fin n→ℝ) :=
  (∑ i,Real.log (C₁ i))+pairLogConst γ ξ

lemma physical_chord_relative_limit (z w : ℂ) :
    Tendsto (fun u : ℝ => 2*‖z-w‖/
       (Real.sqrt (1+u^2*‖z‖^2)*Real.sqrt (1+u^2*‖w‖^2))) (𝓝 0) (𝓝 (2*‖z-w‖)) := by
  have hz (v : ℂ) : Tendsto (fun u : ℝ => Real.sqrt (1+u^2*‖v‖^2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => Real.sqrt (1+s^2*‖v‖^2)) := by fun_prop
    simpa using (hc.continuousAt (x:=0)).tendsto
  simpa using (tendsto_const_nhds (x:=2*‖z-w‖)).div ((hz z).mul (hz w)) (by norm_num)

theorem physical_separated_log_limit {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ)
    (hξ : Function.Injective ξ) (prior : SeparatedSpherePrior σ γ ξ) {c : ℝ}
    (hc : 0<c) (hMargin : ∀ ij∈pairSet n, c<2*‖ξ ij.1-ξ ij.2‖)
    {I : Type*} (f : Filter I) (N : I→ℕ) (b : I→ℝ)
    (hN : Tendsto N f atTop) (hb : ∀ᶠ a in f, 0<b a)
    (hScale : Tendsto (fun a=>geoScale (N a) (b a)) f (𝓝 0))
    (hErr : Tendsto (fun a=>radialError (N a) (b a)) f (𝓝 0)) :
    Tendsto (fun a=>physicalLogScaled σ γ ξ (N a) (b a)) f
      (𝓝 (matchingLogCoefficient γ ξ prior.C₁)) := by
  have hN2 : ∀ᶠ a in f, 2≤N a := hN (eventually_ge_atTop (2:ℕ))
  have hN0 : ∀ᶠ a in f, 0<N a := hN2.mono (fun a ha=>by omega)
  let ℓ := fun a=> c*geoScale (N a) (b a)
  have hℓp : ∀ᶠ a in f, 0<ℓ a := by
    filter_upwards [hN0,hb] with a hNa hba
    exact mul_pos hc (div_pos hba (Real.sqrt_pos.2 (by exact_mod_cast hNa)))
  have hℓL : Tendsto ℓ f (𝓝 0) := by simpa [ℓ] using hScale.const_mul c
  have hℓ1 := hℓL.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hSepEach (ij : Fin n×Fin n) (hij : ij∈pairSet n) :
      ∀ᶠ a in f, ℓ a<actualChord ξ (N a) (b a) ij := by
    have hlim := (physical_chord_relative_limit (ξ ij.1) (ξ ij.2)).comp hScale
    have hnear := hlim.eventually (lt_mem_nhds (hMargin ij hij))
    filter_upwards [hN0,hb,hnear] with a hNa hba hh
    have ht : 0<geoScale (N a) (b a) := div_pos hba (Real.sqrt_pos.2 (by exact_mod_cast hNa))
    have h := mul_lt_mul_of_pos_right hh ht
    unfold ℓ actualChord
    rw [actual_scaled_chord ht.le]
    simpa [Function.comp_def,← mul_div_assoc,mul_assoc,mul_comm,mul_left_comm] using h
  have hSep : ∀ᶠ a in f, ∀ ij∈pairSet n, ℓ a<actualChord ξ (N a) (b a) ij :=
    (eventually_all_finset _).2 (fun ij hij=>hSepEach ij hij)
  have hE : Tendsto (fun a=>klError (N a) (ℓ a)) f (𝓝 0) := by
    refine (show Tendsto (fun a=>radialError (N a) (b a)/(c^(2/3:ℝ))) f (𝓝 0) by simpa using hErr.div_const (c^(2/3:ℝ))).congr' ?_
    filter_upwards [hN0,hb] with a hna hba
    exact (kl_error_reduction hna hba hc).symm
  have hErad := hE.eventually (gt_mem_nhds prior.errorRadiusPos)
  have hRem : Tendsto (fun a=>separatedLogError σ γ ξ (N a) (b a)) f (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa using hE.const_mul prior.errorConstant)
    filter_upwards [hN2,hb,hℓp,hℓ1,hSep,hErad] with a hna hba hlp hl1 hsep he
    simpa [Real.norm_eq_abs] using prior.separated _ _ _ hna hba hlp (le_of_lt (show ℓ a<1 from hl1)) hsep (le_of_lt (show klError (N a) (ℓ a)<prior.errorRadius from he))
  have hOne : Tendsto (fun a=>oneLogCentered σ γ (N a)) f (𝓝 (∑ i,Real.log (prior.C₁ i))) := by
    unfold oneLogCentered
    exact tendsto_finset_sum _ (fun i _=>(prior.oneCharge i).comp hN)
  have hGeo0 : Tendsto (fun a=>geoLogError γ ξ (geoScale (N a) (b a))) f (𝓝 0) := by
    simpa [geoLog_at_zero] using (geoLog_cont γ ξ).tendsto.comp hScale
  refine (show Tendsto (fun a=>oneLogCentered σ γ (N a)+pairLogConst γ ξ+
      geoLogError γ ξ (geoScale (N a) (b a))+separatedLogError σ γ ξ (N a) (b a)) f
      (𝓝 (matchingLogCoefficient γ ξ prior.C₁)) from
    by simpa [matchingLogCoefficient] using ((hOne.add_const (pairLogConst γ ξ)).add hGeo0).add hRem).congr' ?_
  filter_upwards [hN0,hb] with a hna hba
  exact (physical_log_normalization σ γ ξ hξ hna hba).symm
end
end FHActual
