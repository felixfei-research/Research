import LondonActualSoftNewtonRadialMass

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_soft_density_dilation {δ:ℝ}(hd:0<δ)(y x:E):
    londonSoftNewtonDensity δ y x=
      (δ^3)⁻¹*londonSoftNewtonDensity 1 (0:E) (δ⁻¹ • (x-y)):=by
  have hn:‖(0:E)-δ⁻¹ • (x-y)‖=δ⁻¹*‖y-x‖:=by
    rw [show (0:E)-δ⁻¹ • (x-y)=-(δ⁻¹ • (x-y)) by abel,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),norm_sub_rev x y]
  unfold londonSoftNewtonDensity londonSoftCoulomb
  rw [hn]
  have he:δ^2+‖y-x‖^2=δ^2*(1+(δ⁻¹*‖y-x‖)^2):=by field_simp [hd.ne']
  rw [he,Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd.le]
  norm_num
  field_simp [hd.ne']
  <;> ring

theorem actual_london_soft_density_test_dilation
    (hDim:Module.finrank ℝ E=3){δ:ℝ}(hd:0<δ)(y:E)(U:E→ℝ):
    (∫x,londonSoftNewtonDensity δ y x*U x ∂μ)=
      ∫z,londonSoftNewtonDensity 1 (0:E) z*U (y+δ • z) ∂μ:=by
  let ζ:=fun z=>londonSoftNewtonDensity 1 (0:E) z*U (y+δ • z)
  have hEq(x:E):londonSoftNewtonDensity δ y x*U x=londonBlob ζ y δ x:=by
    rw [actual_london_soft_density_dilation hd]
    unfold londonBlob ζ
    have H:y+δ • (δ⁻¹ • (x-y))=x:=by rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul];abel
    rw [H]
    ring
  simp_rw [hEq]
  exact actual_london_blob_mass μ hDim ζ y hd

theorem actual_london_compact_scalar_bound (U:E→ℝ)(hU:Continuous U)
    {R:ℝ}(hs:∀x,R≤‖x‖→U x=0):
    ∃C:ℝ,0≤C ∧ ∀x,‖U x‖≤C:=by
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:E) R).bddAbove_image hU.norm.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx:x∈closedBall (0:E) R
  · exact (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · have H:R≤‖x‖:=by
      have hh:¬dist x (0:E)≤R:=fun h=>hx (mem_closedBall.mpr h)
      rw [dist_zero_right] at hh
      exact (lt_of_not_ge hh).le
    rw [hs x H,norm_zero]
    exact le_max_left _ _

/-- Literal softened point charge is an approximate identity of
mass 3 μ(unit ball), proved by actual dilation and Bochner DCT. -/
theorem actual_london_soft_density_test_limit
    (hDim:Module.finrank ℝ E=3)(y:E)(U:E→ℝ)(hU:Continuous U)
    {C:ℝ}(_hC:0≤C)(hUB:∀x,‖U x‖≤C):
    Tendsto (fun n:ℕ=>∫x,londonSoftNewtonDensity (1/((n:ℝ)+1)) y x*U x ∂μ) atTop
      (𝓝 (3*μ.real (ball (0:E) 1)*U y)):=by
  let ρ:=londonSoftNewtonDensity 1 (0:E)
  have H:=actual_london_soft_unit_charge_mass μ hDim
  have hρ:Continuous ρ:=by
    unfold ρ londonSoftNewtonDensity
    have hK:= (actual_london_soft_newton_continuous (by norm_num:0<(1:ℝ)) (0:E)).1
    have hK':Continuous (fun x=>londonSoftCoulomb 1 x (0:E)):=by
      convert hK using 1
      funext x
      exact actual_london_soft_coulomb_symm 1 x 0
    fun_prop
  have hδ:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hE(n:ℕ):(∫x,londonSoftNewtonDensity (1/((n:ℝ)+1)) y x*U x ∂μ)=
      ∫z,ρ z*U (y+(1/((n:ℝ)+1)) • z) ∂μ:=
    actual_london_soft_density_test_dilation μ hDim (by positivity) y U
  simp_rw [hE]
  have hL:Tendsto (fun n:ℕ=>∫z,ρ z*U (y+(1/((n:ℝ)+1)) • z) ∂μ) atTop
      (𝓝 (∫z,ρ z*U y ∂μ)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun z=>‖ρ z‖*C) ?_ ?_ (H.1.norm.mul_const C) ?_
    · apply Eventually.of_forall
      intro n
      have hZ:Continuous (fun z:E=>ρ z*U (y+(1/((n:ℝ)+1)) • z)):=by fun_prop
      exact hZ.aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      exact Eventually.of_forall (fun z=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hUB _) (norm_nonneg _))
    · apply Eventually.of_forall
      intro z
      have hZ:Tendsto (fun n:ℕ=>y+(1/((n:ℝ)+1)) • z) atTop (𝓝 y):=by
        simpa using tendsto_const_nhds.add (hδ.smul_const z)
      exact tendsto_const_nhds.mul (hU.continuousAt.tendsto.comp hZ)
  rw [integral_mul_const,H.2] at hL
  exact hL

#print axioms actual_london_soft_density_dilation
#print axioms actual_london_soft_density_test_dilation
#print axioms actual_london_compact_scalar_bound
#print axioms actual_london_soft_density_test_limit
end
end LondonLower
