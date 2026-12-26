import LondonActualHydrogenCuspNewton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonNeutralPairPotential (a x z:E):ℝ:=
  ‖a‖⁻¹+‖a+z-x‖⁻¹-‖a+z‖⁻¹-‖a-x‖⁻¹

lemma london_neutral_pair_swap (a x z:E):
    londonNeutralPairPotential a x z=londonNeutralPairPotential (-a) z x:=by
  unfold londonNeutralPairPotential
  rw [show -a+x-z= -(a+z-x) by abel,show -a+x= -(a-x) by abel,show -a-z= -(a+z) by abel]
  simp only [norm_neg]
  ring

/-- Exact one-sided ground average of the literal neutral interaction,
with the actual (cusped) cutoff orbital and disjoint physical cell
supports. No Newton input remains. -/
theorem actual_london_hydrogen_neutral_pair_ground_average (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    {s:ℝ}(hs:0<s)(a z:E)(hsa:s≤‖a‖)(hz:‖z‖≤‖a‖/10):
    let ρ:=fun x:E=>(londonGroundCutOrbital μ χ s x)^2
    Integrable (fun x:E=>ρ x*londonNeutralPairPotential a x z) μ ∧
    (∫x:E,ρ x*londonNeutralPairPotential a x z ∂μ)=0:=by
  intro ρ
  have hsA:s/10<‖a‖:=by linarith
  have haTri:‖a‖≤‖a+z‖+‖z‖:=by
    simpa using norm_sub_le (a+z) z
  have hsAz:s/10<‖a+z‖:=by linarith
  obtain ⟨haI,haEq⟩:=actual_london_hydrogen_cutoff_neutral_exterior μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs a hsA
  obtain ⟨hazI,hazEq⟩:=actual_london_hydrogen_cutoff_neutral_exterior μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs (a+z) hsAz
  have hR:= (actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs).2.1
  have hrI:Integrable ρ μ:=hR.1
  have hrM:(∫x:E,ρ x ∂μ)=1:=hR.2
  change Integrable (fun x:E=>ρ x*‖a-x‖⁻¹) μ at haI
  change Integrable (fun x:E=>ρ x*‖a+z-x‖⁻¹) μ at hazI
  change (∫x:E,ρ x*‖a-x‖⁻¹ ∂μ)=‖a‖⁻¹ at haEq
  change (∫x:E,ρ x*‖a+z-x‖⁻¹ ∂μ)=‖a+z‖⁻¹ at hazEq
  have hEq:(fun x:E=>ρ x*londonNeutralPairPotential a x z)=
      fun x:E=>ρ x*‖a‖⁻¹+ρ x*‖a+z-x‖⁻¹-ρ x*‖a+z‖⁻¹-ρ x*‖a-x‖⁻¹:=by
    funext x; unfold londonNeutralPairPotential; ring
  rw [hEq]
  have hA:=hrI.mul_const (‖a‖⁻¹)
  have hZ:=hrI.mul_const (‖a+z‖⁻¹)
  refine ⟨((hA.add hazI).sub hZ).sub haI,?_⟩
  have h1:=integral_sub ((hA.add hazI).sub hZ) haI
  have h2:=integral_sub (hA.add hazI) hZ
  have h3:=integral_add hA hazI
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2 h3
  rw [h1,h2,h3,integral_mul_const,integral_mul_const,hrM,haEq,hazEq]
  ring

lemma london_neutral_pair_uniform_kernel_bound (a x z:E)(ha:0<‖a‖)
    (hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10):
    |londonNeutralPairPotential a x z|≤8*‖a‖⁻¹:=by
  have H(t u:ℝ)(ht:t∈Icc (-1:ℝ) 1)(hu:u∈Icc (-1:ℝ) 1):
      ‖a+t•x+u•z‖⁻¹≤2*‖a‖⁻¹:=by
    have hsep:=actual_london_coulomb_path_separation a x z ha hx hz t u ht hu
    have hb:0<‖a‖/2:=by positivity
    calc
      _≤(‖a‖/2)⁻¹:=(inv_le_inv₀ (hb.trans_le hsep) hb).2 hsep
      _=_:=by field_simp [ha.ne']
  have hA:‖a+z-x‖⁻¹≤2*‖a‖⁻¹:=by
    convert H (-1) 1 (by norm_num) (by norm_num) using 2
    simp; abel
  have hB:‖a+z‖⁻¹≤2*‖a‖⁻¹:=by simpa using H 0 1 (by norm_num) (by norm_num)
  have hC:‖a-x‖⁻¹≤2*‖a‖⁻¹:=by simpa [sub_eq_add_neg] using H (-1) 0 (by norm_num) (by norm_num)
  rw [abs_le]
  unfold londonNeutralPairPotential
  have pA:0≤‖a+z-x‖⁻¹:=by positivity
  have pB:0≤‖a+z‖⁻¹:=by positivity
  have pC:0≤‖a-x‖⁻¹:=by positivity
  have p0:0≤‖a‖⁻¹:=by positivity
  constructor <;> linarith

lemma london_neutral_pair_expectation_integrable (a:E)(ha:0<‖a‖)
    (f g:E→ℝ)(hf:Integrable f μ)(hg:Integrable g μ)
    (hfs:∀x:E,‖a‖/10≤‖x‖→f x=0)(hgs:∀x:E,‖a‖/10≤‖x‖→g x=0):
    Integrable (fun p:E×E=>f p.1*g p.2*londonNeutralPairPotential a p.1 p.2) (μ.prod μ):=by
  have hMeas:Measurable (fun p:E×E=>londonNeutralPairPotential a p.1 p.2):=by
    unfold londonNeutralPairPotential
    measurability
  apply ((hf.abs.mul_prod hg.abs).mul_const (8*‖a‖⁻¹)).mono'
  · exact (hf.1.comp_fst.mul hg.1.comp_snd).mul hMeas.aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    by_cases h1:‖a‖/10≤‖p.1‖
    · simp [hfs _ h1]
    · by_cases h2:‖a‖/10≤‖p.2‖
      · simp [hgs _ h2]
      · rw [Real.norm_eq_abs,abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (london_neutral_pair_uniform_kernel_bound a p.1 p.2 ha (le_of_not_ge h1) (le_of_not_ge h2))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Arbitrary compact signed or positive second-site density coupled
to the actual radial cutoff hydrogen neutral reference: exact
zero energy from the literal two-body interaction. -/
theorem actual_london_hydrogen_neutral_pair_expectation_zero (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    {s:ℝ}(hs:0<s)(a:E)(hsa:s≤‖a‖)(g:E→ℝ)(hg:Integrable g μ)
    (hgs:∀z:E,‖a‖/10≤‖z‖→g z=0):
    let ρ:=fun x:E=>(londonGroundCutOrbital μ χ s x)^2
    Integrable (fun p:E×E=>ρ p.1*g p.2*londonNeutralPairPotential a p.1 p.2) (μ.prod μ) ∧
    (∫p:E×E,ρ p.1*g p.2*londonNeutralPairPotential a p.1 p.2 ∂μ.prod μ)=0:=by
  intro ρ
  have hCut:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs
  have hf:Integrable ρ μ:=hCut.2.1.1
  have hfs:∀x:E,‖a‖/10≤‖x‖→ρ x=0:=by
    intro x hx
    unfold ρ
    rw [hCut.2.2.2 x (by linarith),zero_pow (by decide:2≠0)]
  have hI:=london_neutral_pair_expectation_integrable μ a (hs.trans_le hsa) ρ g hf hg hfs hgs
  refine ⟨hI,?_⟩
  rw [integral_prod_symm _ hI]
  have H:∀z:E,(∫x:E,ρ x*g z*londonNeutralPairPotential a x z ∂μ)=0:=by
    intro z
    by_cases hz:‖a‖/10≤‖z‖
    · simp [hgs z hz]
    · have H:=(actual_london_hydrogen_neutral_pair_ground_average μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs a z hsa (le_of_not_ge hz)).2
      change (∫x:E,ρ x*londonNeutralPairPotential a x z ∂μ)=0 at H
      calc
        _=∫x:E,g z*(ρ x*londonNeutralPairPotential a x z) ∂μ:=by congr 1; funext x; ring
        _=_:=by rw [integral_const_mul,H,mul_zero]
  simp_rw [H]
  simp

#print axioms actual_london_hydrogen_neutral_pair_ground_average
#print axioms actual_london_hydrogen_neutral_pair_expectation_zero
end
end LondonLower
