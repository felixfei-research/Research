import LondonActualNeutralDipoleTaylor
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_dipole_angular_bound (e x z:E)(he:‖e‖=1):
    |londonDipoleAngular e x z|≤4*‖x‖*‖z‖:=by
  have H1:=abs_real_inner_le_norm x z
  have H2:=abs_real_inner_le_norm e x
  have H3:=abs_real_inner_le_norm e z
  rw [he,one_mul] at H2 H3
  have H:=mul_le_mul H2 H3 (abs_nonneg _) (norm_nonneg x)
  unfold londonDipoleAngular
  calc
    _≤|⟪x,z⟫_ℝ|+|3*⟪e,x⟫_ℝ*⟪e,z⟫_ℝ|:=by simpa [sub_eq_add_neg] using abs_add_le ⟪x,z⟫_ℝ (-(3*⟪e,x⟫_ℝ*⟪e,z⟫_ℝ))
    _≤4*‖x‖*‖z‖:=by
      simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(3:ℝ))]
      nlinarith only [H1,H]

/-- Physical compact pair wave times the normalized hydrogen product.
The L¹ bound follows from actual L² normalization and the elementary
Young product inequality. -/
lemma london_pair_hydrogen_overlap_l1 (hDim:Module.finrank ℝ E=3)
    (ψ:E×E→ℝ)(hψ:MemLp ψ 2 (μ.prod μ)){K:ℝ}
    (hK:(∫p:E×E,ψ p^2 ∂μ.prod μ)≤K):
    let g:=londonHydrogenOrbital μ
    let F:=fun p:E×E=>ψ p*g p.1*g p.2
    Integrable F (μ.prod μ) ∧ (∫p:E×E,|F p| ∂μ.prod μ)≤(K+1)/2:=by
  intro g F
  have hg:=actual_london_hydrogen_normalized_density μ hDim
  have hgc:Continuous g:=by unfold g londonHydrogenOrbital londonHydrogenRaw; fun_prop
  let G:=fun p:E×E=>g p.1*g p.2
  have hGi:Integrable (fun p:E×E=>G p^2) (μ.prod μ):=by
    simp only [G,mul_pow]
    exact hg.1.mul_prod hg.1
  have hGn:(∫p:E×E,G p^2 ∂μ.prod μ)=1:=by
    simp only [G,mul_pow]
    rw [integral_prod_mul (fun x:E=>g x^2) (fun x:E=>g x^2)]; change (∫x:E,londonHydrogenOrbital μ x^2 ∂μ)*(∫x:E,londonHydrogenOrbital μ x^2 ∂μ)=1; rw [hg.2.1,one_mul]
  have hD:∀p:E×E,|F p|≤(ψ p^2+G p^2)/2:=by
    intro p
    change |ψ p*g p.1*g p.2|≤_
    rw [mul_assoc,abs_mul,←sq_abs (ψ p),←sq_abs (G p)]
    change |ψ p| * |G p|≤_
    nlinarith only [sq_nonneg (|ψ p|-|G p|)]
  have hDom:Integrable (fun p:E×E=>(ψ p^2+G p^2)/2) (μ.prod μ):=(hψ.integrable_sq.add hGi).div_const 2
  have hI:Integrable F (μ.prod μ):=by
    apply hDom.mono' ((hψ.aestronglyMeasurable.mul (hgc.aestronglyMeasurable.comp_fst)).mul (hgc.aestronglyMeasurable.comp_snd))
    apply Eventually.of_forall
    intro p; exact hD p
  refine ⟨hI,?_⟩
  have H:=integral_mono hI.abs hDom hD
  rw [integral_div,integral_add hψ.integrable_sq hGi,hGn] at H
  linarith

/-- Actual pair cross term on compact support with true hydrogen
product: quantitative dipole readout and Taylor remainder. -/
theorem actual_london_pair_dipole_readout (hDim:Module.finrank ℝ E=3)
    (ψ:E×E→ℝ)(hψ:MemLp ψ 2 (μ.prod μ))
    {L K:ℝ}(hL:0≤L)(hK:0≤K)(hψK:(∫p:E×E,ψ p^2 ∂μ.prod μ)≤K)
    (hSuppL:∀x z:E,L≤‖x‖→ψ (x,z)=0)
    (hSuppR:∀x z:E,L≤‖z‖→ψ (x,z)=0)
    (a:E)(ha:0<‖a‖)(hLsmall:L≤‖a‖/10):
    let g:=londonHydrogenOrbital μ
    let F:=fun p:E×E=>ψ p*g p.1*g p.2
    let e:=‖a‖⁻¹ • a
    let V:=fun p:E×E=>F p*londonNeutralPairPotential a p.1 p.2
    let D:=fun p:E×E=>F p*londonDipoleAngular e p.1 p.2
    Integrable V (μ.prod μ) ∧ Integrable D (μ.prod μ) ∧
    |(∫p:E×E,D p ∂μ.prod μ)|≤4*L^2*((K+1)/2) ∧
    |(∫p:E×E,V p ∂μ.prod μ)-(‖a‖^3)⁻¹*(∫p:E×E,D p ∂μ.prod μ)|≤
      768*L^3*(‖a‖^4)⁻¹*((K+1)/2):=by
  intro g F e V D
  obtain ⟨hF,hFbound⟩:=london_pair_hydrogen_overlap_l1 μ hDim ψ hψ hψK
  have he:‖e‖=1:=by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne']
  have hDpt:∀p:E×E,|D p|≤4*L^2* |F p|:=by
    intro p
    by_cases h1:L≤‖p.1‖
    · simp [D,F,hSuppL _ _ h1]
    · by_cases h2:L≤‖p.2‖
      · simp [D,F,hSuppR _ _ h2]
      · unfold D
        rw [abs_mul,mul_comm (4*L^2)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          _≤4*‖p.1‖*‖p.2‖:=london_dipole_angular_bound e p.1 p.2 he
          _≤4*L^2:=by
            have h1':‖p.1‖≤L:=le_of_not_ge h1
            have h2':‖p.2‖≤L:=le_of_not_ge h2
            nlinarith [mul_le_mul h1' h2' (norm_nonneg _) hL]
  have hVpt:∀p:E×E,|V p|≤(8*‖a‖⁻¹)* |F p|:=by
    intro p
    by_cases h1:L≤‖p.1‖
    · simp [V,F,hSuppL _ _ h1]
    · by_cases h2:L≤‖p.2‖
      · simp [V,F,hSuppR _ _ h2]
      · unfold V
        rw [abs_mul,mul_comm (8*‖a‖⁻¹)]
        exact mul_le_mul_of_nonneg_left (london_neutral_pair_uniform_kernel_bound a p.1 p.2 ha
          ((le_of_not_ge h1).trans hLsmall) ((le_of_not_ge h2).trans hLsmall)) (abs_nonneg _)
  have hDm:Measurable (fun p:E×E=>londonDipoleAngular e p.1 p.2):=by
    exact (show Continuous (fun p:E×E=>londonDipoleAngular e p.1 p.2) by unfold londonDipoleAngular; fun_prop).measurable
  have hVm:Measurable (fun p:E×E=>londonNeutralPairPotential a p.1 p.2):=by unfold londonNeutralPairPotential; measurability
  have hDi:Integrable D (μ.prod μ):=((hF.abs.const_mul (4*L^2)).mono' (hF.1.mul hDm.aestronglyMeasurable) (Eventually.of_forall (fun p=>by change ‖D p‖≤4*L^2* |F p|; simpa only [Real.norm_eq_abs] using hDpt p)))
  have hVi:Integrable V (μ.prod μ):=((hF.abs.const_mul (8*‖a‖⁻¹)).mono' (hF.1.mul hVm.aestronglyMeasurable) (Eventually.of_forall (fun p=>by change ‖V p‖≤8*‖a‖⁻¹* |F p|; simpa only [Real.norm_eq_abs] using hVpt p)))
  let C:=768*L^3*(‖a‖^4)⁻¹
  have hC:0≤C:=by unfold C; positivity
  have hRsmall:∀p:E×E,|V p-(‖a‖^3)⁻¹*D p|≤C* |F p|:=by
    intro p
    by_cases h1:L≤‖p.1‖
    · simp [D,V,F,hSuppL _ _ h1]
    · by_cases h2:L≤‖p.2‖
      · simp [D,V,F,hSuppR _ _ h2]
      · have hEq:V p-(‖a‖^3)⁻¹*D p=F p*(londonNeutralPairPotential a p.1 p.2-(‖a‖^3)⁻¹*londonDipoleAngular e p.1 p.2):=by unfold V D; ring
        rw [hEq,abs_mul,mul_comm C]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have H:=actual_london_neutral_dipole_expansion a p.1 p.2 ha
            ((le_of_not_ge h1).trans hLsmall) ((le_of_not_ge h2).trans hLsmall)
        change |londonNeutralPairPotential a p.1 p.2-(‖a‖^3)⁻¹*londonDipoleAngular e p.1 p.2|≤_ at H
        calc
          _≤384*‖p.1‖*‖p.2‖*(‖p.1‖+‖p.2‖)*(‖a‖^4)⁻¹:=H
          _≤384*L*L*(L+L)*(‖a‖^4)⁻¹:=by
            have h1':‖p.1‖≤L:=le_of_not_ge h1
            have h2':‖p.2‖≤L:=le_of_not_ge h2
            gcongr
          _=C:=by unfold C; ring
  refine ⟨hVi,hDi,?_,?_⟩
  · have H:=integral_mono hDi.abs (hF.abs.const_mul (4*L^2)) hDpt
    rw [integral_const_mul] at H
    exact (abs_integral_le_integral_abs).trans (H.trans (mul_le_mul_of_nonneg_left hFbound (by positivity)))
  · have hRi:Integrable (fun p:E×E=>V p-(‖a‖^3)⁻¹*D p) (μ.prod μ):=hVi.sub (hDi.const_mul _)
    have H:=integral_mono hRi.abs (hF.abs.const_mul C) hRsmall
    rw [integral_const_mul] at H
    have H2:=abs_integral_le_integral_abs (μ:=μ.prod μ) (f:=fun p:E×E=>V p-(‖a‖^3)⁻¹*D p)
    rw [integral_sub hVi (hDi.const_mul _),integral_const_mul] at H2
    exact H2.trans (H.trans (mul_le_mul_of_nonneg_left hFbound hC))

#print axioms actual_london_pair_dipole_readout
end
end LondonLower
