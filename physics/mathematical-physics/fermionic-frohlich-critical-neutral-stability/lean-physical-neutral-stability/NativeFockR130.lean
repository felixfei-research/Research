import NativeFockR129

/-! Literal unshifted finite Fock norm estimates and fixed-radius
trace laws. No abstract field operator hypothesis. The adjustable
Young constants will provide fixed-N infinitesimal form bounds. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem fixed_radius_H_memLp (r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace)(l:Fin 3):
    MemLp (fixedRadiusH r i l X) 2 volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hHm:Measurable (fixedRadialH l):=unit_radial_H_measurable _ hχ l
  have hHI:Integrable (fun y=>‖fixedRadialH l y‖^2) volume:=unit_radial_H_sq_integrable _ hχ hright hχb l
  exact (memLp_two_iff_integrable_sq_norm (scaled_profile_measurable _ _ hHm _).aestronglyMeasurable).mpr
    (actual_scaled_profile_sq_integrable _ _ hr _ hHI _)

theorem fixed_radius_L_memLp (r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace):
    MemLp (fixedRadiusL r i X) 2 volume:=fixed_long_memLp r hr (X i)

theorem fixed_radius_H_trace (r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace)(l:Fin 3):
    smearEnergy (fixedRadiusH r i l X)=r*smearEnergy (fixedRadialH l) := by
  unfold smearEnergy fixedRadiusH
  rw [actual_scaled_profile_sq_integral r _ hr]
  have h:r⁻¹^2*r^3=r:=by field_simp [hr.ne']
  rw [h]

theorem fixed_radius_L_trace (r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace):
    smearEnergy (fixedRadiusL r i X)=r⁻¹*smearEnergy fixedRadialLong := by
  unfold smearEnergy fixedRadiusL
  rw [actual_scaled_profile_sq_integral r _ hr]
  have h:((r⁻¹)^2)^2*r^3=r⁻¹:=by field_simp [hr.ne']
  rw [h]

theorem zero_shifted_number_eq (K:ℕ)(ψ:∀ n,Sector n→E)
    (hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))(hB:∀ n≤K,Bosonic (ψ n)):
    shiftedNumberActual K 0 ψ=unshiftedNumberActual K ψ := by
  rw [physical_shifted_number_square K 0 ψ MemLp.zero hψ hB]
  simp [fieldExpectationActual,annihilate,contraction,pairEnergy,smearEnergy]

theorem unshifted_field_energy_bound (K:ℕ)(f:PhysSpace→ℝ)(ψ:∀ n,Sector n→E)
    (hf:MemLp f 2 volume)(hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))(hB:∀ n≤K,Bosonic (ψ n)):
    fieldEnergyActual K f 0 ψ≤4*smearEnergy f*unshiftedNumberActual K ψ+
      2*smearEnergy f*finiteFockEnergy K ψ := by
  have H:=physical_single_shifted_ann_bound K f 0 ψ hf MemLp.zero hψ
  have hz:scalarOverlap f 0=0:=by simp [scalarOverlap]
  rw [hz,zero_shifted_number_eq K ψ hψ hB] at H
  have H2:=actual_fieldEnergy_bound K f 0 ψ hf hψ
  rw [physical_shifted_Fock_CCR K f 0 ψ hf hψ hB] at H2
  linarith only [H,H2]

theorem unshifted_field_expectation_bound (K:ℕ)(f:PhysSpace→ℝ)(ψ:∀ n,Sector n→E)
    (hf:MemLp f 2 volume)(hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))(hB:∀ n≤K,Bosonic (ψ n)):
    |fieldExpectationActual K f ψ|≤2*√(finiteFockEnergy K ψ)*√(smearEnergy f*unshiftedNumberActual K ψ) := by
  have H:=physical_residual_field_expectation_bound K f 0 ψ hf MemLp.zero hψ hB
  have hz:scalarOverlap f 0=0:=by simp [scalarOverlap]
  rw [hz,zero_shifted_number_eq K ψ hψ hB,physical_field_expectation_square K f 0 ψ hf hψ hB] at H
  simpa using H

theorem unshifted_number_nonneg (K:ℕ)(ψ:∀ n,Sector n→E):0≤unshiftedNumberActual K ψ :=
  Finset.sum_nonneg (fun _ _=>mul_nonneg (by positivity) (integral_nonneg (fun _=>sq_nonneg _)))

theorem ordinary_field_pairing_young (K:ℕ)(f:PhysSpace→ℝ)(p ψ:∀ n,Sector n→E)
    (hf:MemLp f 2 volume)(hp:∀ n≤K,MemLp (p n) 2 (ν n))(hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))
    (hB:∀ n≤K,Bosonic (ψ n))(α ε:ℝ)(hα:0≤α)(hε:0<ε):
    2*√α*|physical_pairing K f 0 p ψ|≤
      ε*finiteFockEnergy K p+(α/ε)*(4*smearEnergy f*unshiftedNumberActual K ψ+
      2*smearEnergy f*finiteFockEnergy K ψ) := by
  have hBmem(n:ℕ):MemLp (shiftedFieldAction K f 0 ψ n) 2 (ν n):=
    (action_annihilator_memLp K f 0 ψ hf hψ n).add (action_creator_memLp K f 0 ψ hf hψ n)
  have hpair:=finite_pair_abs_le K p (shiftedFieldAction K f 0 ψ) hp (fun n _=>hBmem n)
  have hE:=actual_field_restricted_energy_le K f 0 ψ
  have hA0:=finiteFockEnergy_nonneg K p
  have hB0:0≤fieldEnergyActual K f 0 ψ:=(finiteFockEnergy_nonneg K _).trans hE
  have hF:=unshifted_field_energy_bound K f ψ hf hψ hB
  calc
    _≤2*√α*(√(finiteFockEnergy K p)*√(finiteFockEnergy K (shiftedFieldAction K f 0 ψ))):=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _≤2*√α*(√(finiteFockEnergy K p)*√(fieldEnergyActual K f 0 ψ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)) (by positivity)
    _≤ε*finiteFockEnergy K p+(α/ε)*fieldEnergyActual K f 0 ψ:=by
      have h1:=Real.sq_sqrt hA0
      have h2:=Real.sq_sqrt hB0
      have h3:=Real.sq_sqrt hα
      have h4:=Real.sq_sqrt hε.le
      have h5:0<√ε:=Real.sqrt_pos.2 hε
      have ht:=sq_nonneg (√ε*√(finiteFockEnergy K p)-√α/√ε*√(fieldEnergyActual K f 0 ψ))
      rw [sub_sq,mul_pow,mul_pow,div_pow,h1,h2,h3,h4] at ht
      have he:2*(√ε*√(finiteFockEnergy K p))*(√α/√ε*√(fieldEnergyActual K f 0 ψ))=
        2*√α*(√(finiteFockEnergy K p)*√(fieldEnergyActual K f 0 ψ)):=by field_simp [h5.ne']
      rw [he] at ht
      linarith
    _≤_:=add_le_add_left (mul_le_mul_of_nonneg_left hF (div_nonneg hα hε.le)) _

theorem ordinary_field_expectation_young (K:ℕ)(f:PhysSpace→ℝ)(ψ:∀ n,Sector n→E)
    (hf:MemLp f 2 volume)(hψ:∀ n≤K,MemLp (ψ n) 2 (ν n))(hB:∀ n≤K,Bosonic (ψ n))
    (α ε:ℝ)(hα:0≤α)(hε:0<ε):
    √α*|fieldExpectationActual K f ψ|≤ε*unshiftedNumberActual K ψ+
      (α/ε)*smearEnergy f*finiteFockEnergy K ψ := by
  have hP:=finiteFockEnergy_nonneg K ψ
  have hG:=unshifted_number_nonneg K ψ
  have hF0:0≤smearEnergy f:=integral_nonneg (fun _=>sq_nonneg _)
  have H:=unshifted_field_expectation_bound K f ψ hf hψ hB
  calc
    _≤√α*(2*√(finiteFockEnergy K ψ)*√(smearEnergy f*unshiftedNumberActual K ψ)):=
      mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)
    _≤ε*unshiftedNumberActual K ψ+(α/ε)*smearEnergy f*finiteFockEnergy K ψ:=by
      rw [Real.sqrt_mul hF0]
      have h1:=Real.sq_sqrt hP
      have h2:=Real.sq_sqrt hG
      have h3:=Real.sq_sqrt hα
      have h4:=Real.sq_sqrt hε.le
      have h5:0<√ε:=Real.sqrt_pos.2 hε
      have h6:=Real.sq_sqrt hF0
      have ht:=sq_nonneg (√ε*√(unshiftedNumberActual K ψ)-(√α/√ε*√(smearEnergy f))*√(finiteFockEnergy K ψ))
      rw [sub_sq,mul_pow,mul_pow,mul_pow,div_pow,h1,h2,h3,h4,h6] at ht
      have he:2*(√ε*√(unshiftedNumberActual K ψ))*((√α/√ε*√(smearEnergy f))*√(finiteFockEnergy K ψ))=
        √α*(2*√(finiteFockEnergy K ψ)*(√(smearEnergy f)*√(unshiftedNumberActual K ψ))):=by field_simp [h5.ne']
      rw [he] at ht
      linarith

end NeutralFrohlichFock
