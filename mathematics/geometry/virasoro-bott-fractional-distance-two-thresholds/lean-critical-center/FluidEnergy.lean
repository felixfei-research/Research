import PhysicalCommutator
import PeriodicFourier
import CriticalEnergy

open AddCircle MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem haar_coeff_sub (f g : C(AddCircle (2*Real.pi),ℂ)) (k : ℤ) :
    fourierCoeff (f-g : C(AddCircle (2*Real.pi),ℂ)) k = fourierCoeff f k - fourierCoeff g k := by
  unfold fourierCoeff
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, smul_sub]
  apply integral_sub
  · exact ((fourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  · exact ((fourier (-k)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact

/-- Critical energy differential inequality at a physical time slice
satisfying the log-Jacobian Eulerian transport equation. -/
theorem physical_energy_rhs
    (u u' b b' b'' b''' bt : C(AddCircle (2*Real.pi),ℂ))
    (hreal : ∀ x, conj (u x) = u x)
    (hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (u' x) x)
    (hb : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b y) (b' x) x)
    (hb' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b' y) (b'' x) x)
    (hb'' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b'' y) (b''' x) x)
    (hpde : ∀ x, bt x + u x * b' x = u' x)
    (hu₂ : Summable fun n : ℤ => |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2)
    (hb₂ : Summable fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff b n‖^2)
    (he : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff b k‖ * ‖fourierCoeff bt k‖) :
    let U := Real.sqrt (∑' n : ℤ, |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2)
    let E := ∑' n : ℤ, |(n:ℝ)| * ‖fourierCoeff b n‖^2
    (∑' k : ℤ, 2 * |(k:ℝ)| * (conj (fourierCoeff b k) * fourierCoeff bt k).re)
      ≤ 2 * U * Real.sqrt E + 2 * U * E := by
  let F := fun k : ℤ => (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff u' k).re
  let S := fun k : ℤ => (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) *
    fourierCoeff (u*b' : C(AddCircle (2*Real.pi),ℂ)) k).re
  let R := fun k : ℤ => (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff bt k).re
  have hEq : bt = u' - u*b' := by ext x; exact eq_sub_of_add_eq (hpde x)
  have hpt (k : ℤ) : R k = F k - S k := by
    change (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff bt k).re = _
    rw [hEq,haar_coeff_sub,mul_sub,Complex.sub_re]
  have hR : Summable R := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ he
    intro k
    change ‖(Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff bt k).re‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by simp only [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_abs,Complex.norm_conj]; rfl)
  obtain ⟨hF,hFbd⟩ := actual_critical_forcing u u' b hu hu₂ hb₂
  have hS : Summable S := (hF.sub hR).congr fun k => by
    change F k - R k = S k
    rw [hpt]; ring
  have hSbd := actual_critical_transport u b b' b'' b''' hreal hb hb' hb'' hu₂ hb₂
  change |∑' k, S k| ≤ _ at hSbd
  have hmain (k : ℤ) : 2 * |(k:ℝ)| * (conj (fourierCoeff b k)*fourierCoeff bt k).re = 2*R k := by
    change _ = 2*(Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff bt k).re
    rw [mul_assoc (Complex.ofReal _) , Complex.re_ofReal_mul]
    ring
  simp_rw [hmain,hR.tsum_mul_left]
  have heq : (∑' k, R k) = (∑' k, F k) - ∑' k, S k := by
    simp_rw [hpt]
    exact hF.tsum_sub hS
  rw [heq]
  dsimp only at hFbd ⊢
  have B1 := (le_abs_self (∑' k, F k)).trans hFbd
  have B2 := (neg_le_abs (∑' k, S k)).trans hSbd
  linarith only [B1,B2]
#print axioms physical_energy_rhs
end VirasoroCritical
end
