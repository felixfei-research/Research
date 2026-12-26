import LondonActualNeutralGroundPair
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_signed_neutral_pair_equals_coulomb (a:E)(ha:0<‖a‖)
    (τ σ:E→ℝ)(hτ:Integrable τ μ)(hσ:Integrable σ μ)
    (hτ0:(∫x:E,τ x ∂μ)=0)(hσ0:(∫x:E,σ x ∂μ)=0)
    (hτs:∀x:E,‖a‖/10≤‖x‖→τ x=0)(hσs:∀x:E,‖a‖/10≤‖x‖→σ x=0):
    (∫p:E×E,τ p.1*σ p.2*londonNeutralPairPotential a p.1 p.2 ∂μ.prod μ)=
      ∫p:E×E,τ p.1*σ p.2*‖a+p.2-p.1‖⁻¹ ∂μ.prod μ:=by
  let R:=‖a‖/2
  have hR:0<R:=by positivity
  let K:=fun t u:ℝ=>fun p:E×E=>τ p.1*σ p.2*‖a+t•p.1+u•p.2‖⁻¹
  have hI:∀t u:ℝ,t∈Icc (-1:ℝ) 1→u∈Icc (-1:ℝ) 1→Integrable (K t u) (μ.prod μ):=by
    intro t u ht hu
    have hMeas:Measurable (fun p:E×E=>‖a+t•p.1+u•p.2‖⁻¹):=by measurability
    apply ((hτ.abs.mul_prod hσ.abs).mul_const R⁻¹).mono'
    · exact (hτ.1.comp_fst.mul hσ.1.comp_snd).mul hMeas.aestronglyMeasurable
    · apply Eventually.of_forall
      intro p
      by_cases h1:‖a‖/10≤‖p.1‖
      · simp [K,hτs _ h1]
      · by_cases h2:‖a‖/10≤‖p.2‖
        · simp [K,hσs _ h2]
        · have H:=actual_london_coulomb_path_separation a p.1 p.2 ha (le_of_not_ge h1) (le_of_not_ge h2) t u ht hu
          have hInv:‖a+t•p.1+u•p.2‖⁻¹≤R⁻¹:=(inv_le_inv₀ (hR.trans_le H) hR).2 H
          unfold K
          rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left hInv (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hK00: (∫p:E×E,K 0 0 p ∂μ.prod μ)=0:=by
    unfold K
    simp only [zero_smul,add_zero]
    rw [integral_mul_const,integral_prod_mul,hτ0,zero_mul,zero_mul]
  have hK01: (∫p:E×E,K 0 1 p ∂μ.prod μ)=0:=by
    unfold K
    simp only [zero_smul,one_smul,add_zero]
    change (∫p:E×E,τ p.1*σ p.2*‖a+p.2‖⁻¹ ∂μ.prod μ)=0
    simp_rw [mul_assoc]
    rw [integral_prod_mul τ (fun z:E=>σ z*‖a+z‖⁻¹),hτ0,zero_mul]
  have hK10: (∫p:E×E,K (-1) 0 p ∂μ.prod μ)=0:=by
    unfold K
    simp only [neg_smul,one_smul,zero_smul,add_zero]
    have H:(fun p:E×E=>τ p.1*σ p.2*‖a+-p.1‖⁻¹)=fun p:E×E=>(τ p.1*‖a+-p.1‖⁻¹)*σ p.2:=by
      funext p; ring
    rw [H,integral_prod_mul (fun z:E=>τ z*‖a+ -z‖⁻¹) σ,hσ0,mul_zero]
  have hEq:(fun p:E×E=>τ p.1*σ p.2*londonNeutralPairPotential a p.1 p.2)=
      K 0 0+K (-1) 1-K 0 1-K (-1) 0:=by
    funext p
    unfold londonNeutralPairPotential K
    simp only [Pi.add_apply,Pi.sub_apply,zero_smul,one_smul,neg_smul,add_zero]
    rw [show a+ -p.1+p.2=a+p.2-p.1 by abel,show a+ -p.1=a-p.1 by abel]
    ring
  have hI00:=hI 0 0 (by norm_num) (by norm_num)
  have hI11:=hI (-1) 1 (by norm_num) (by norm_num)
  have hI01:=hI 0 1 (by norm_num) (by norm_num)
  have hI10:=hI (-1) 0 (by norm_num) (by norm_num)
  rw [hEq]
  have h1:=integral_sub ((hI00.add hI11).sub hI01) hI10
  have h2:=integral_sub (hI00.add hI11) hI01
  have h3:=integral_add hI00 hI11
  change (∫p:E×E,(K 0 0+K (-1) 1-K 0 1-K (-1) 0) p ∂μ.prod μ)=_
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2 h3 ⊢
  rw [h1,h2,h3,hK00,hK01,hK10]
  simp only [zero_add,sub_zero]
  congr 1
  funext p
  unfold K
  simp only [one_smul,neg_smul]
  rw [show a+ -p.1+p.2=a+p.2-p.1 by abel]

/-- Full physical reference cancellation between arbitrary two actual
cutoff hydrogen sites, in the presence of genuine signed density
corrections. This removes the remaining baseline terms from the
cross-group interaction: the result is exactly the signed-signed
Coulomb integral used in R19. -/
theorem actual_london_neutral_cross_reduces_to_signed_coulomb (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    {s t:ℝ}(hs:0<s)(ht:0<t)(a:E)(hsa:s≤‖a‖)(hta:t≤‖a‖)
    (τ σ:E→ℝ)(hτ:Integrable τ μ)(hσ:Integrable σ μ)
    (hτ0:(∫x:E,τ x ∂μ)=0)(hσ0:(∫x:E,σ x ∂μ)=0)
    (hτs:∀x:E,‖a‖/10≤‖x‖→τ x=0)(hσs:∀x:E,‖a‖/10≤‖x‖→σ x=0):
    let ρ:=fun x:E=>(londonGroundCutOrbital μ χ s x)^2
    let ζ:=fun x:E=>(londonGroundCutOrbital μ χ t x)^2
    Integrable (fun p:E×E=>(ρ p.1+τ p.1)*(ζ p.2+σ p.2)*londonNeutralPairPotential a p.1 p.2) (μ.prod μ) ∧
    (∫p:E×E,(ρ p.1+τ p.1)*(ζ p.2+σ p.2)*londonNeutralPairPotential a p.1 p.2 ∂μ.prod μ)=
      ∫p:E×E,τ p.1*σ p.2*‖a+p.2-p.1‖⁻¹ ∂μ.prod μ:=by
  intro ρ ζ
  have hCut1:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs
  have hCut2:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout ht
  have hr:Integrable ρ μ:=hCut1.2.1.1
  have hz:Integrable ζ μ:=hCut2.2.1.1
  have hrs:∀x:E,‖a‖/10≤‖x‖→ρ x=0:=by intro x hx; simp [ρ,hCut1.2.2.2 x (by linarith: s/10≤‖x‖)]
  have hzs:∀x:E,‖a‖/10≤‖x‖→ζ x=0:=by intro x hx; simp [ζ,hCut2.2.2.2 x (by linarith: t/10≤‖x‖)]
  let V:=fun f g:E→ℝ=>fun p:E×E=>f p.1*g p.2*londonNeutralPairPotential a p.1 p.2
  have hRZ:Integrable (V ρ ζ) (μ.prod μ) ∧ (∫p:E×E,V ρ ζ p ∂μ.prod μ)=0:=
    actual_london_hydrogen_neutral_pair_expectation_zero μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs a hsa ζ hz hzs
  have hRS:Integrable (V ρ σ) (μ.prod μ) ∧ (∫p:E×E,V ρ σ p ∂μ.prod μ)=0:=
    actual_london_hydrogen_neutral_pair_expectation_zero μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs a hsa σ hσ hσs
  have hTZ:Integrable (V τ ζ) (μ.prod μ) ∧ (∫p:E×E,V τ ζ p ∂μ.prod μ)=0:=by
    refine ⟨london_neutral_pair_expectation_integrable μ a (ht.trans_le hta) τ ζ hτ hz hτs hzs,?_⟩
    have hh:=(actual_london_hydrogen_neutral_pair_expectation_zero μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out ht (-a)
      (by simpa using hta) τ hτ (by simpa using hτs)).2
    rw [←integral_prod_swap]
    change (∫p:E×E,τ p.2*ζ p.1*londonNeutralPairPotential a p.2 p.1 ∂μ.prod μ)=0
    simp_rw [london_neutral_pair_swap a,mul_comm (τ _) (ζ _)]
    exact hh
  have hTS:Integrable (V τ σ) (μ.prod μ):=london_neutral_pair_expectation_integrable μ a (hs.trans_le hsa) τ σ hτ hσ hτs hσs
  have hEq:(fun p:E×E=>(ρ p.1+τ p.1)*(ζ p.2+σ p.2)*londonNeutralPairPotential a p.1 p.2)=V ρ ζ+V ρ σ+V τ ζ+V τ σ:=by
    funext p
    dsimp [V]
    ring
  rw [hEq]
  refine ⟨((hRZ.1.add hRS.1).add hTZ.1).add hTS,?_⟩
  have h1:=integral_add ((hRZ.1.add hRS.1).add hTZ.1) hTS
  have h2:=integral_add (hRZ.1.add hRS.1) hTZ.1
  have h3:=integral_add hRZ.1 hRS.1
  change (∫p:E×E,(V ρ ζ+V ρ σ+V τ ζ+V τ σ) p ∂μ.prod μ)=_
  simp only [Pi.add_apply] at h1 h2 h3 ⊢
  rw [h1,h2,h3,hRZ.2,hRS.2,hTZ.2]
  simp only [zero_add]
  exact london_signed_neutral_pair_equals_coulomb μ a (hs.trans_le hsa) τ σ hτ hσ hτ0 hσ0 hτs hσs

#print axioms actual_london_neutral_cross_reduces_to_signed_coulomb
end
end LondonLower
