import LondonActualDipolePairReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_sqrt_inverse_deficit {m:ℝ}(hlo:1/2≤m)(hhi:m≤1):
    1≤(Real.sqrt m)⁻¹ ∧ (Real.sqrt m)⁻¹≤2 ∧
      (Real.sqrt m)⁻¹-1≤2*(1-m):=by
  have hm:0<m:=by linarith
  have hsq:0<Real.sqrt m:=Real.sqrt_pos.2 hm
  have H:=Real.sq_sqrt hm.le
  have hLow:m≤Real.sqrt m:=(Real.le_sqrt hm.le hm.le).2 (by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hhi)])
  have hHigh:Real.sqrt m≤1:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hhi⟩
  have hHalf:1/2≤Real.sqrt m:=hlo.trans hLow
  refine ⟨?_,?_,?_⟩
  · exact one_le_inv_iff₀.mpr ⟨hsq,hHigh⟩
  · rw [←one_div]; exact (div_le_iff₀ hsq).2 (by linarith)
  · have hInv: (Real.sqrt m)⁻¹≤2:=by rw [←one_div]; exact (div_le_iff₀ hsq).2 (by linarith)
    have hDiff:0≤1-Real.sqrt m:=by linarith
    calc
      _=(1-Real.sqrt m)*(Real.sqrt m)⁻¹:=by field_simp [hsq.ne'] <;> ring
      _≤(1-Real.sqrt m)*2:=mul_le_mul_of_nonneg_left hInv hDiff
      _≤2*(1-m):=by linarith

/-- The exact pair cross term used in the upper correlated trial:
cutoff supports see the unchanged hydrogen ground times the known
normalizers, and the actual integrated neutral interaction is its
dipole readout plus a relative R⁻¹/tail error. -/
theorem actual_london_cutoff_pair_dipole_readout (hDim:Module.finrank ℝ E=3)
    (χ:ℝ→ℝ)(hχ:Continuous χ)(hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (ψ:E×E→ℝ)(hψ:MemLp ψ 2 (μ.prod μ))
    {L K:ℝ}(hL:0≤L)(hK:0≤K)(hψK:(∫p:E×E,ψ p^2 ∂μ.prod μ)≤K)
    (hSuppL:∀x z:E,L≤‖x‖→ψ (x,z)=0)
    (hSuppR:∀x z:E,L≤‖z‖→ψ (x,z)=0)
    {s t:ℝ}(hs:0<s)(ht:0<t)(hLs:L≤s/20)(hLt:L≤t/20)
    (hβs:1/2≤londonGroundCutMass μ χ s)(hβt:1/2≤londonGroundCutMass μ χ t)
    (a:E)(ha:0<‖a‖)(hLsmall:L≤‖a‖/10):
    let g:=londonHydrogenOrbital μ
    let φ:=londonGroundCutOrbital μ χ s
    let η:=londonGroundCutOrbital μ χ t
    let D:=fun p:E×E=>ψ p*g p.1*g p.2*londonDipoleAngular (‖a‖⁻¹ • a) p.1 p.2
    let V:=fun p:E×E=>ψ p*φ p.1*η p.2*londonNeutralPairPotential a p.1 p.2
    Integrable V (μ.prod μ) ∧
    |(∫p:E×E,V p ∂μ.prod μ)-(‖a‖^3)⁻¹*(∫p:E×E,D p ∂μ.prod μ)|≤
      3072*L^3*(‖a‖^4)⁻¹*((K+1)/2)
      +16*(londonGroundTail s+londonGroundTail t)*L^2*(‖a‖^3)⁻¹*((K+1)/2):=by
  intro g φ η D V
  let U:=fun p:E×E=>ψ p*g p.1*g p.2*londonNeutralPairPotential a p.1 p.2
  let α:=(Real.sqrt (londonGroundCutMass μ χ s))⁻¹
  let β:=(Real.sqrt (londonGroundCutMass μ χ t))⁻¹
  have hsM:=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs).1
  have htM:=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout ht).1
  obtain ⟨hα1,hα2,hαd⟩:=london_sqrt_inverse_deficit hβs hsM.2.1
  obtain ⟨hβ1,hβ2,hβd⟩:=london_sqrt_inverse_deficit hβt htM.2.1
  change 1≤α at hα1
  change α≤2 at hα2
  change α-1≤2*(1-londonGroundCutMass μ χ s) at hαd
  change 1≤β at hβ1
  change β≤2 at hβ2
  change β-1≤2*(1-londonGroundCutMass μ χ t) at hβd
  have hab1:1≤α*β:=by nlinarith [mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hβ1)]
  have hab4:α*β≤4:=by nlinarith [mul_le_mul hα2 hβ2 (by linarith:0≤β) (by norm_num:0≤(2:ℝ))]
  have habErr:α*β-1≤4*(londonGroundTail s+londonGroundTail t):=by
    have hαd':α-1≤2*londonGroundTail s:=hαd.trans (mul_le_mul_of_nonneg_left hsM.2.2 (by norm_num))
    have hβd':β-1≤2*londonGroundTail t:=hβd.trans (mul_le_mul_of_nonneg_left htM.2.2 (by norm_num))
    have hTs:0≤londonGroundTail s:=by unfold londonGroundTail; positivity
    have hTt:0≤londonGroundTail t:=by unfold londonGroundTail; positivity
    calc
      _=α*(β-1)+(α-1):=by ring
      _≤2*(β-1)+(α-1):=add_le_add_right (mul_le_mul_of_nonneg_right hα2 (by linarith)) _
      _≤4*(londonGroundTail s+londonGroundTail t):=by linarith
  have hEq:V=(fun p:E×E=>(α*β)*U p):=by
    funext p
    by_cases h1:L≤‖p.1‖
    · simp [V,U,hSuppL _ _ h1]
    · by_cases h2:L≤‖p.2‖
      · simp [V,U,hSuppR _ _ h2]
      · have hsIn:‖p.1‖/s≤1/20:=by
          apply (div_le_iff₀ hs).2
          linarith [le_of_not_ge h1,hLs]
        have htIn:‖p.2‖/t≤1/20:=by
          apply (div_le_iff₀ ht).2
          linarith [le_of_not_ge h2,hLt]
        unfold V U φ η londonGroundCutOrbital londonGroundCutRaw α β g
        rw [hχin _ hsIn,hχin _ htIn,mul_one,mul_one,div_eq_mul_inv,div_eq_mul_inv]
        ring
  have H:=actual_london_pair_dipole_readout μ hDim ψ hψ hL hK hψK hSuppL hSuppR a ha hLsmall
  change Integrable U (μ.prod μ) ∧ Integrable D (μ.prod μ) ∧
    |(∫p:E×E,D p ∂μ.prod μ)|≤4*L^2*((K+1)/2) ∧
    |(∫p:E×E,U p ∂μ.prod μ)-(‖a‖^3)⁻¹*(∫p:E×E,D p ∂μ.prod μ)|≤
      768*L^3*(‖a‖^4)⁻¹*((K+1)/2) at H
  rw [hEq]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul]
  let u:=∫p:E×E,U p ∂μ.prod μ
  let d:=(‖a‖^3)⁻¹*(∫p:E×E,D p ∂μ.prod μ)
  change |α*β*u-d|≤_
  have hD:|d|≤4*L^2*(‖a‖^3)⁻¹*((K+1)/2):=by
    unfold d
    rw [abs_mul,abs_of_nonneg (by positivity:0≤(‖a‖^3)⁻¹)]
    calc
      _≤(‖a‖^3)⁻¹*(4*L^2*((K+1)/2)):=mul_le_mul_of_nonneg_left H.2.2.1 (by positivity)
      _=_:=by ring
  have hU:|u-d|≤768*L^3*(‖a‖^4)⁻¹*((K+1)/2):=H.2.2.2
  have hABnon:0≤α*β:=by linarith
  have hABd:0≤α*β-1:=by linarith
  have hLarge:0≤4*L^2*(‖a‖^3)⁻¹*((K+1)/2):=by positivity
  calc
    _=|α*β*(u-d)+(α*β-1)*d|:=by congr 1; ring
    _≤|α*β*(u-d)|+|(α*β-1)*d|:=abs_add_le _ _
    _=α*β*|u-d|+(α*β-1)*|d|:=by simp only [abs_mul,abs_of_nonneg (show 0≤α by linarith),abs_of_nonneg (show 0≤β by linarith),abs_of_nonneg hABd]
    _≤4*(768*L^3*(‖a‖^4)⁻¹*((K+1)/2))
        +4*(londonGroundTail s+londonGroundTail t)*(4*L^2*(‖a‖^3)⁻¹*((K+1)/2)):=by
        exact add_le_add (mul_le_mul hab4 hU (abs_nonneg _) (by norm_num))
          (mul_le_mul habErr hD (abs_nonneg _) (hABd.trans habErr))
    _=_:=by ring

#print axioms actual_london_cutoff_pair_dipole_readout
end
end LondonLower
