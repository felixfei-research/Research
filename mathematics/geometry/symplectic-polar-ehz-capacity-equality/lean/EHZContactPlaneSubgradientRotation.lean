import EHZMintyPrerequisites
import Mathlib.Tactic

/-!
Source-only contact-plane to full-subgradient-rotation bridge for EHZ polar
equality. The input gauge has the literal self-polar dual bound and the
normalized contact-plane identity from the planar reduction. The conclusion
applies to every member of the original real subgradient; no smoothness,
selection, or capacity comparison is built into this file.
-/

noncomputable section
open scoped InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn
section ContactRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Self-polarity in the Euclidean vector coordinate for a dual functional. -/
def SelfPolarGaugeWitness (g : E → ℝ) (J : E →ₗ[ℝ] E) : Prop :=
  ∀ p : E, ∀ t : ℝ, 0 ≤ t →
    (g (J p) ≤ t ↔ ∀ v : E, ⟪p, v⟫_ℝ ≤ t * g v)

/-- The exact unit contact-plane identity, with the original convention
\(\omega(x,y)=\langle Jx,y\rangle\). -/
def UnitContactPlaneWitness (g : E → ℝ) (J : E →ₗ[ℝ] E) : Prop :=
  ∀ x y : E, g x = 1 → g y = 1 → ⟪J x, y⟫_ℝ = 1 →
    ∀ a b : ℝ, g (a • x + b • y) ^ 2 = a ^ 2 + b ^ 2

def gaugeEnergy (g : E → ℝ) (u : E) : ℝ := g u ^ 2 / 2

private theorem linear_le_quadratic_forces_zero {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, t * a ≤ b * t ^ 2) : a = 0 := by
  let t : ℝ := a / (b + 1)
  have hden : 0 < b + 1 := by linarith
  have ht : t * (b + 1) = a := div_mul_cancel₀ _ hden.ne'
  have he : t * a = b * t ^ 2 + t ^ 2 := by
    rw [← ht]
    ring
  have ht0 : t = 0 := by
    by_contra hne
    have hp : 0 < t ^ 2 := sq_pos_of_ne_zero hne
    nlinarith only [h t, he, hp]
  rw [ht0, zero_mul] at ht
  exact ht.symm

private theorem nonnegative_eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  have hp : (x - y) * (x + y) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h' | h'
  · exact sub_eq_zero.mp h'
  · linarith only [h', hx, hy]

/-- The literal Fenchel contact characterization for the squared gauge,
without invoking calculus on the gauge or picking a subgradient. -/
theorem supports_gaugeEnergy_iff_contact (g : E → ℝ) (J : E →ₗ[ℝ] E)
    (hNonneg : ∀ v, 0 ≤ g v)
    (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hDual : SelfPolarGaugeWitness g J) (u p : E) :
    Supports (gaugeEnergy g) u p ↔
      g (J p) = g u ∧ ⟪p, u⟫_ℝ = g u ^ 2 := by
  constructor
  · intro hu
    have he : ⟪p, u⟫_ℝ = g u ^ 2 := by
      apply sub_eq_zero.mp
      apply linear_le_quadratic_forces_zero (b := g u ^ 2 / 2) (by positivity)
      intro t
      have hscaled := hu ((1 + t) • u)
      change g u ^ 2 / 2 + ⟪p, (1 + t) • u - u⟫_ℝ ≤
        g ((1 + t) • u) ^ 2 / 2 at hscaled
      have hs : (1 + t) • u - u = t • u := by
        rw [add_smul, one_smul]
        abel
      rw [hs, real_inner_smul_right, hHom, mul_pow, sq_abs] at hscaled
      nlinarith only [hscaled]
    have hscaled (v : E) (r : ℝ) :
        r * ⟪p, v⟫_ℝ ≤ ((r * g v) ^ 2 + g u ^ 2) / 2 := by
      have hv := hu (r • v)
      change g u ^ 2 / 2 + ⟪p, r • v - u⟫_ℝ ≤ g (r • v) ^ 2 / 2 at hv
      rw [inner_sub_right, real_inner_smul_right, he, hHom, mul_pow, sq_abs] at hv
      nlinarith only [hv]
    have hB (v : E) : ⟪p, v⟫_ℝ ≤ g u * g v := by
      by_cases hz : g v = 0
      · have hv := hDef v hz
        calc
          ⟪p, v⟫_ℝ = 0 := by rw [hv, inner_zero_right]
          _ ≤ g u * g v := by simp [hz]
      · have hvp : 0 < g v := lt_of_le_of_ne (hNonneg v) (fun he : 0 = g v => hz (Eq.symm he))
        by_cases hzu : g u = 0
        · have hq (r : ℝ) : r * ⟪p, v⟫_ℝ ≤ (g v ^ 2 / 2) * r ^ 2 := by
            have q := hscaled v r
            rw [hzu] at q
            nlinarith only [q]
          have hzero :=
            linear_le_quadratic_forces_zero (b := g v ^ 2 / 2) (by positivity) hq
          simp [hzu, hzero]
        · have hup : 0 < g u := lt_of_le_of_ne (hNonneg u) (fun he : 0 = g u => hzu (Eq.symm he))
          let r : ℝ := g u / g v
          have hr : 0 < r := div_pos hup hvp
          have hrv : r * g v = g u := div_mul_cancel₀ _ hz
          have q := hscaled v r
          rw [hrv] at q
          have hprod : r * (g u * g v) = g u ^ 2 := by
            calc
              r * (g u * g v) = g u * (r * g v) := by ring
              _ = g u ^ 2 := by rw [hrv, pow_two]
          apply (mul_le_mul_iff_of_pos_left hr).mp
          rw [hprod]
          linarith only [q]
    have hle : g (J p) ≤ g u := (hDual p (g u) (hNonneg u)).2 hB
    have hge : g u ≤ g (J p) := by
      by_cases hz : g u = 0
      · simpa [hz] using hNonneg (J p)
      · have hup : 0 < g u := lt_of_le_of_ne (hNonneg u) (fun he : 0 = g u => hz (Eq.symm he))
        have hb := (hDual p (g (J p)) (hNonneg (J p))).1 le_rfl u
        rw [he, pow_two] at hb
        exact (mul_le_mul_iff_of_pos_right hup).mp hb
    exact ⟨le_antisymm hle hge, he⟩
  · rintro ⟨hGauge, he⟩ v
    have hv := (hDual p (g (J p)) (hNonneg (J p))).1 le_rfl v
    rw [hGauge] at hv
    change g u ^ 2 / 2 + ⟪p, v - u⟫_ℝ ≤ g v ^ 2 / 2
    rw [inner_sub_right, he]
    nlinarith only [hv, sq_nonneg (g v - g u)]

private theorem inner_J_map_map (J : E →ₗ[ℝ] E)
    (hSkew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ2 : ∀ x, J (J x) = -x) (u p : E) :
    ⟪J u, J p⟫_ℝ = ⟪p, u⟫_ℝ := by
  rw [hSkew u (J p), hJ2 p, inner_neg_right, neg_neg, real_inner_comm u p]

private theorem gauge_sq_on_scaled_contact_plane
    (g : E → ℝ) (J : E →ₗ[ℝ] E)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hSkew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ2 : ∀ x, J (J x) = -x)
    (hPlane : UnitContactPlaneWitness g J) (u p : E)
    (hu : 0 < g u) (hGauge : g (J p) = g u)
    (hPair : ⟪p, u⟫_ℝ = g u ^ 2) (a b : ℝ) :
    g (a • u + b • J p) ^ 2 = g u ^ 2 * (a ^ 2 + b ^ 2) := by
  let d := g u
  let un : E := d⁻¹ • u
  let vn : E := d⁻¹ • J p
  have hd : 0 < d := hu
  have hi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hu1 : g un = 1 := by
    change g (d⁻¹ • u) = 1
    rw [hHom, abs_of_nonneg hi]
    exact inv_mul_cancel₀ hd.ne'
  have hv1 : g vn = 1 := by
    change g (d⁻¹ • J p) = 1
    rw [hHom, abs_of_nonneg hi, hGauge]
    exact inv_mul_cancel₀ hd.ne'
  have hω : ⟪J un, vn⟫_ℝ = 1 := by
    dsimp only [un, vn]
    rw [J.map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_J_map_map J hSkew hJ2, hPair]
    change d⁻¹ * (d⁻¹ * d ^ 2) = 1
    field_simp [hd.ne'] <;> ring
  have hU : d • un = u := by
    dsimp only [un]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hV : d • vn = J p := by
    dsimp only [vn]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hlin : a • u + b • J p = d • (a • un + b • vn) := by
    calc
      a • u + b • J p = a • (d • un) + b • (d • vn) := by rw [hU, hV]
      _ = d • (a • un + b • vn) := by simp [smul_add, smul_smul, mul_comm]
  change g (a • u + b • J p) ^ 2 = d ^ 2 * (a ^ 2 + b ^ 2)
  rw [hlin, hHom, abs_of_nonneg hd.le, mul_pow, hPlane un vn hu1 hv1 hω a b]

/-- The entire supporting graph of the squared gauge rotates exactly at
quarter angle. This is the non-differentiability-sensitive implication from
the literal unit contact-plane identity, not merely a chosen orbit. -/
theorem supports_rotates_of_unit_contact_plane
    (g : E → ℝ) (J : E →ₗ[ℝ] E)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hDual : SelfPolarGaugeWitness g J)
    (hSkew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ2 : ∀ x, J (J x) = -x)
    (hPlane : UnitContactPlaneWitness g J) (a : ℝ) (ha : 2 * a ^ 2 = 1) :
    ∀ u p, Supports (gaugeEnergy g) u p →
      Supports (gaugeEnergy g) (a • u + a • J p) (a • p + a • J u) := by
  intro u p h
  have hContact := (supports_gaugeEnergy_iff_contact g J hNonneg hDef hHom hDual u p).1 h
  obtain ⟨hGauge, he⟩ := hContact
  by_cases hz : g u = 0
  · have hu := hDef u hz
    have hJp := hDef (J p) (hGauge.trans hz)
    have hp : p = 0 := by
      have hn : -p = 0 := by rw [← hJ2 p, hJp, map_zero]
      exact neg_eq_zero.mp hn
    subst u
    subst p
    simpa using h
  · have hu : 0 < g u := lt_of_le_of_ne (hNonneg u) (fun he : 0 = g u => hz (Eq.symm he))
    let r : E := a • u + a • J p
    let s : E := a • p + a • J u
    have haa : a ^ 2 + a ^ 2 = 1 := by linarith only [ha]
    have hgr : g r ^ 2 = g u ^ 2 := by
      change g (a • u + a • J p) ^ 2 = g u ^ 2
      rw [gauge_sq_on_scaled_contact_plane g J hHom hSkew hJ2 hPlane
        u p hu hGauge he a a, haa, mul_one]
    have hJs : J s = a • J p + (-a) • u := by
      dsimp only [s]
      simp only [map_add, map_smul, hJ2, smul_neg, neg_smul]
    have hgs : g (J s) ^ 2 = g u ^ 2 := by
      rw [hJs]
      calc
        g (a • J p + (-a) • u) ^ 2 = g ((-a) • u + a • J p) ^ 2 := by rw [add_comm]
        _ = g u ^ 2 * ((-a) ^ 2 + a ^ 2) :=
          gauge_sq_on_scaled_contact_plane g J hHom hSkew hJ2 hPlane u p hu hGauge he (-a) a
        _ = g u ^ 2 := by rw [neg_sq, haa, mul_one]
    have hpp : ⟪p, J p⟫_ℝ = 0 := by
      have h' := hSkew p p
      rw [real_inner_comm p (J p)] at h'
      linarith only [h']
    have huu : ⟪J u, u⟫_ℝ = 0 := by
      have h' := hSkew u u
      rw [real_inner_comm (J u) u] at h'
      linarith only [h']
    have hPair : ⟪s, r⟫_ℝ = g r ^ 2 := by
      rw [hgr]
      change ⟪a • p + a • J u, a • u + a • J p⟫_ℝ = g u ^ 2
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hpp, huu, inner_J_map_map J hSkew hJ2, he]
      calc
        _ = (2 * a ^ 2) * g u ^ 2 := by ring
        _ = _ := by rw [ha, one_mul]
    have hEq : g (J s) = g r :=
      nonnegative_eq_of_sq_eq (hNonneg _) (hNonneg _) (hgs.trans hgr.symm)
    exact (supports_gaugeEnergy_iff_contact g J hNonneg hDef hHom hDual r s).2 ⟨hEq, hPair⟩

end ContactRotation
end EHZQuarterTurn

#print axioms EHZQuarterTurn.supports_gaugeEnergy_iff_contact
#print axioms EHZQuarterTurn.supports_rotates_of_unit_contact_plane
