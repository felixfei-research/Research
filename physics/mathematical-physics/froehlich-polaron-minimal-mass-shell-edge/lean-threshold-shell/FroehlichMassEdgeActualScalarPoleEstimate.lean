/-
The exact uncut Fröhlich scalar identity as input to its physical L²
pole estimate. The energy is E(q)+1-e, and the form factor is evaluated
at k=P-q; there is no division by the threshold denominator itself.
-/
import FroehlichMassEdgeActualPhysicalShell
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace FroehlichMassEdge

def uncutFormFactor (α : ℝ) (k : Momentum) : ℝ :=
  Real.sqrt α/(Real.sqrt 2*Real.pi*‖k‖)

def formFactorFloor (α M : ℝ) : ℝ := Real.sqrt α/(Real.sqrt 2*Real.pi*M)

theorem form_factor_floor_pos {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    0 < formFactorFloor α M := by
  unfold formFactorFloor
  exact div_pos (Real.sqrt_pos.2 hα)
    (mul_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) Real.pi_pos) hM)

theorem actual_uncut_local_form_factor_floor {α M : ℝ} (k : Momentum)
    (hk : k ≠ 0) (hM : ‖k‖ ≤ M) :
    formFactorFloor α M ≤ uncutFormFactor α k := by
  have hc : 0 < Real.sqrt 2*Real.pi :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) Real.pi_pos
  unfold formFactorFloor uncutFormFactor
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg α)
    (mul_pos hc (norm_pos_iff.2 hk))
    (mul_le_mul_of_nonneg_left hM hc.le)

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The shifted annihilation field A is q ↦ a(P-q)Φ in the application.
The statement uses the complex inner product and the exact plus-field
sign convention. This input must hold for the uncut vector. -/
def ScalarPullThrough (α : ℝ) (P : Momentum) (E : Momentum → ℝ)
    (e ρ : ℝ) (ψ A : Momentum → H) (Φ : H) : Prop :=
  ∀ᵐ q : Momentum ∂volume, ‖q‖ < ρ →
    ((E q+1-e : ℝ) : ℂ)*⟪ψ q,A q⟫_ℂ =
      -((uncutFormFactor α (P-q) : ℝ) : ℂ)*⟪ψ q,Φ⟫_ℂ

theorem norm_overlap_change (p q v : H) (hv : ‖v‖ = 1) :
    ‖⟪p,v⟫_ℂ‖ ≤ ‖⟪q,v⟫_ℂ‖ + ‖p-q‖ := by
  have he : ⟪p,v⟫_ℂ = ⟪q,v⟫_ℂ+⟪p-q,v⟫_ℂ := by
    rw [inner_sub_left]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_left (by
    simpa only [hv,mul_one] using norm_inner_le_norm (p-q) v) _)

private theorem scalar_pole_norm {ψ A Φ : H} {d g m G D : ℝ}
    (hψ : ‖ψ‖ = 1) (hd0 : 0 ≤ d) (hd : d ≤ D) (hD : 0 < D)
    (hg : 0 ≤ g) (hgG : g ≤ G) (hm : 0 ≤ m) (hΦ : m ≤ ‖⟪ψ,Φ⟫_ℂ‖)
    (hEq : (d : ℂ)*⟪ψ,A⟫_ℂ = -(G : ℂ)*⟪ψ,Φ⟫_ℂ) :
    g*m/D ≤ ‖A‖ := by
  have hG : 0 ≤ G := hg.trans hgG
  have hNormEq : d*‖⟪ψ,A⟫_ℂ‖ = G*‖⟪ψ,Φ⟫_ℂ‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hEq
    simpa only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hd0,abs_of_nonneg hG] using h
  apply (div_le_iff₀ hD).2
  calc
    g*m ≤ G*‖⟪ψ,Φ⟫_ℂ‖ := mul_le_mul hgG hΦ hm hG
    _ = d*‖⟪ψ,A⟫_ℂ‖ := hNormEq.symm
    _ ≤ D*‖A‖ := mul_le_mul hd
      (by simpa only [hψ,one_mul] using norm_inner_le_norm ψ A) (norm_nonneg _) hD.le
    _ = ‖A‖*D := mul_comm _ _

theorem actual_pull_through_shell_mass
    (α : ℝ) (P : Momentum) (E : Momentum → ℝ) (e ρ r g m D : ℝ)
    (ψ A : Momentum → H) (Φ : H) (hr : 0 < r) (hρ : 2*r ≤ ρ)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hD : 0 < D)
    (hI : Integrable (fun q : Momentum => ‖A q‖^2))
    (hPull : ScalarPullThrough α P E e ρ ψ A Φ)
    (hLoc : ∀ q ∈ shell r, ‖ψ q‖ = 1 ∧ 0 ≤ E q+1-e ∧ E q+1-e ≤ D ∧
      g ≤ uncutFormFactor α (P-q) ∧ m ≤ ‖⟪ψ q,Φ⟫_ℂ‖) :
    (g*m/D)^2*r^3*shellUnitMass ≤ ∫ q, ‖A q‖^2 := by
  refine shell_mass_from_ae_lower r hr _ _ hI (Eventually.of_forall fun q => sq_nonneg _) ?_
  apply (ae_restrict_iff' (shell_measurable r)).2
  unfold ScalarPullThrough at hPull
  filter_upwards [hPull] with q hq hS
  obtain ⟨hN,hd0,hd,hG,hO⟩ := hLoc q hS
  have hSmall : ‖q‖ < ρ := ((mem_shell r q).1 hS).2.trans_le hρ
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hg hm) hD.le)
    (scalar_pole_norm hN hd0 hd hD hg hG hm hO (hq hSmall)) 2

end Hilbert
end FroehlichMassEdge

#print axioms FroehlichMassEdge.actual_uncut_local_form_factor_floor
#print axioms FroehlichMassEdge.actual_pull_through_shell_mass
