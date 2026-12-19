import FHMesoscopicMain

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace FHActual
noncomputable section

lemma positive_common_bound {A : Type*} {S : Finset A} (h : A→ℝ)
    (hp : ∀ x∈S,0<h x) : ∃ c>0, ∀ x∈S,c<h x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a s ha ih =>
    have hPa := hp a (Finset.mem_insert_self _ _)
    obtain ⟨d,hd,hD⟩ := ih (fun x hx=>hp x (Finset.mem_insert_of_mem hx))
    refine ⟨min d (h a/2),lt_min hd (by positivity),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hD x hx)

lemma stereographic_common_margin {n : ℕ} (ξ : Fin n→ℂ) (hξ : Function.Injective ξ) :
    ∃ c>0,∀ ij∈pairSet n,c<2*‖ξ ij.1-ξ ij.2‖ := by
  apply positive_common_bound
  intro ij hij
  have hx : ξ ij.1≠ξ ij.2 := fun he => (Finset.mem_filter.mp hij).2.ne (hξ he)
  exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))

/-- The two actual conclusions: the large-distance asymptotic for
the regularized microscopic profile and the mesoscopic spherical
moment asymptotic. The independent KL separated formula and the
manuscript's Eq. (9) comparison are explicit premises. -/
theorem spherical_fh_large_distance_and_mesoscopic {n : ℕ}
    (σ : Measure Point) [IsProbabilityMeasure σ]
    (hSphere : ∀ᵐ z ∂σ, z 0^2+z 1^2+z 2^2=1)
    (γ : Fin n→ℝ) (_hγ : ∀ i,0<γ i ∧ γ i<2) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    (_center : (∑ i,γ i • ξ i)=0)
    (prior : SeparatedSpherePrior σ γ ξ)
    (one : ℝ→ℝ) (_oneAgrees : ∀ i,one (γ i)=prior.C₁ i)
    (_oneChargeBeta : let a := totalCharge γ/2; let β := a-(⌊a⌋₊:ℝ)
      Tendsto (fun N : ℕ => (N:ℝ)^(-((2*β)^2/8))*physicalOneMoment σ (2*β) N)
        atTop (𝓝 (one (2*β))))
    (h : MicroscopicComparison σ (exactCapConstant (totalCharge γ/2) one) γ ξ) :
    (Tendsto (fun b => actualProfile (exactCapConstant (totalCharge γ/2) one) γ ξ b /
      (b^(-pairTotal γ)*matchingConstant γ ξ prior.C₁)) atTop (𝓝 1)) ∧
    (∀ b : ℕ→ℝ, Tendsto (fun N=>geoScale N (b N)) atTop (𝓝 0) →
      (∀ᶠ N : ℕ in atTop,(Real.log (N:ℝ))^12≤b N) →
      Tendsto (fun N=>physicalMoment σ γ ξ N (b N)/
        ((N:ℝ)^((totalCharge γ)^2/8)*actualProfile (exactCapConstant (totalCharge γ/2) one) γ ξ (b N)))
        atTop (𝓝 1)) := by
  obtain ⟨c,hc,hm⟩ := stereographic_common_margin ξ hξ
  exact printed_eq3_and_mesoscopic_eq1 σ γ ξ hξ prior hc hm one h

#print axioms spherical_fh_large_distance_and_mesoscopic
end
end FHActual

namespace FHActual
noncomputable section

/-- Direct separated-range corollary with the explicit matched constant.
Unlike the profile matching, this requires no microscopic Eq. (9). -/
theorem mesoscopic_explicit_constant_without_overlap {n : ℕ}
    (σ : MeasureTheory.Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ)
    (hξ : Function.Injective ξ) (prior : SeparatedSpherePrior σ γ ξ)
    (b : ℕ→ℝ) (hScale : Filter.Tendsto (fun N=>geoScale N (b N)) Filter.atTop (𝓝 0))
    (hBig : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N:ℝ))^12≤b N) :
    Filter.Tendsto (fun N=> physicalMoment σ γ ξ N (b N)/
      ((N:ℝ)^((totalCharge γ)^2/8)*(b N)^(-pairTotal γ)*matchingConstant γ ξ prior.C₁))
      Filter.atTop (𝓝 1) := by
  obtain ⟨c,hc,hm⟩ := stereographic_common_margin ξ hξ
  have hLog : Filter.Tendsto (fun N : ℕ=>Real.log (N:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ N : ℕ in Filter.atTop, 0<b N := by
    filter_upwards [hBig,hLog (eventually_gt_atTop (0:ℝ))] with N hN hP
    exact (pow_pos (show 0<Real.log (N:ℝ) from hP) _).trans_le hN
  have h := physical_separated_log_limit σ γ ξ hξ prior hc hm Filter.atTop id b
    tendsto_id hb hScale (rapid_separation_error id b tendsto_id hBig)
  let C := matchingConstant γ ξ prior.C₁
  have hC : 0<C := by unfold C; rw [←matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos]; positivity
  have hE := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos] at hE
  have hF := hE.div_const C
  change Filter.Tendsto _ Filter.atTop (𝓝 (C/C)) at hF
  rw [div_self hC.ne'] at hF
  refine hF.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hb] with N hN hB
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  change Real.exp (physicalLogScaled σ γ ξ N (b N))/C=_
  unfold physicalLogScaled physicalLogNormalized
  rw [Real.exp_add,Real.exp_sub,Real.exp_log (prior.physicalPos N (b N) hN hB),
    Real.rpow_neg hB.le]
  have heN : Real.exp ((totalCharge γ)^2/8*Real.log (N:ℝ))=(N:ℝ)^((totalCharge γ)^2/8) := by
    rw [Real.rpow_def_of_pos hN',mul_comm]
  have heB : Real.exp (pairTotal γ*Real.log (b N))=(b N)^(pairTotal γ) := by
    rw [Real.rpow_def_of_pos hB,mul_comm]
  rw [heN,heB]
  change physicalMoment σ γ ξ N (b N) / (N:ℝ)^((totalCharge γ)^2/8)*(b N)^(pairTotal γ)/C =
    physicalMoment σ γ ξ N (b N) / ((N:ℝ)^((totalCharge γ)^2/8)*((b N)^(pairTotal γ))⁻¹*C)
  field_simp [(Real.rpow_pos_of_pos hN' _).ne',(Real.rpow_pos_of_pos hB _).ne',hC.ne']
end
end FHActual
