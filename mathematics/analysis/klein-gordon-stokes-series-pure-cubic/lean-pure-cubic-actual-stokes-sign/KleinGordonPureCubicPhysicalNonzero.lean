import KleinGordonPureCubicBarrierInterface

open Set Filter
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1300000

theorem third_sine_coefficient_smul_vector (z : ℂ) :
    thirdSineCoefficient (z • thirdSineVector)=z := by
  unfold thirdSineCoefficient thirdSineVector
  change (2*Complex.I)*(z*((AddMonoidAlgebra.single 3 (-Complex.I/2)+AddMonoidAlgebra.single (-3) (Complex.I/2):Fourier) 3))=z
  simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- In the externally supplied named GGSZ profiles the original Stokes
constant is the actual absolute series, uniquely determined by the
original asymptotic coefficient in equation (3.13). -/
theorem ggsz_named_stokes_coefficient
    (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (Gu Gs : ℂ→Wiener) (T κ : ℝ) (hT : 0<T) (hκ : 0≤κ)
    (hu : GGSZProfile (shiftedOddCoefficient c) Gu (-Complex.I) T κ)
    (hs : GGSZProfile (shiftedOddCoefficient c) Gs Complex.I T κ)
    (Cin : ℂ) (hExternal : Tendsto
      (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) • (Gu (r:ℂ)-Gs (r:ℂ)))
      atTop (nhds (Cin • thirdSineVector))) :
    Cin=∑' k,stokesThirdSeriesTerm c k := by
  have h := (ggsz_stokes_series_formula_of_external_profiles c C q hc3 hC hq hc Gu Gs T κ hT hκ hu hs).2
  have he := tendsto_nhds_unique hExternal h
  simpa only [third_sine_coefficient_smul_vector] using congrArg thirdSineCoefficient he

/-- Quantitative nonvanishing of the actual named pure-focusing-cubic
Stokes coefficient in GGSZ's original sine normalization. The explicit
external profiles and their coefficient asymptotic are the sole
pre-existing theorem inputs. The series sign and matching are checked. -/
theorem ggsz_pure_cubic_physical_nonzero
    (Gu Gs : ℂ→Wiener) (T κ : ℝ) (hT : 0<T) (hκ : 0≤κ)
    (hu : GGSZProfile (shiftedOddCoefficient pureCubicCoefficient) Gu (-Complex.I) T κ)
    (hs : GGSZProfile (shiftedOddCoefficient pureCubicCoefficient) Gs Complex.I T κ)
    (Cin : ℂ) (hExternal : Tendsto
      (fun r:ℝ=>Complex.exp ((r:ℂ)*(firstOddResonance:ℂ)) • (Gu (r:ℂ)-Gs (r:ℂ)))
      atTop (nhds (Cin • thirdSineVector))) :
    74*Real.pi/135≤Cin.im ∧ 0<Cin.im ∧ Cin≠0 := by
  have hc : ∀ j,3≤j→Odd j→‖pureCubicCoefficient j‖≤(1:ℝ)*(1:ℝ)^j := by
    intro j hj hodd
    by_cases h : j=3
    · subst j;norm_num [pureCubicCoefficient_three,norm_div]
    · simp [pureCubicCoefficient,h]
  rw [ggsz_named_stokes_coefficient pureCubicCoefficient 1 1 pureCubicCoefficient_three
    zero_le_one zero_le_one hc Gu Gs T κ hT hκ hu hs Cin hExternal]
  obtain ⟨hb,hpos⟩ := actual_pure_cubic_stokes_nonzero
  exact ⟨hb,hpos,fun h=>by rw [h,Complex.zero_im] at hpos;exact (lt_irrefl 0 hpos)⟩

end KGActual
#print axioms KGActual.ggsz_named_stokes_coefficient
#print axioms KGActual.ggsz_pure_cubic_physical_nonzero
