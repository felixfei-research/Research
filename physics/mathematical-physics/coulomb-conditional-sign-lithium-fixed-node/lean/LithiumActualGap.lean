import LithiumActualCusp
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set
noncomputable section
namespace LithiumCoulomb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def groundUnitSphere (P : Submodule ℝ H) : Set H := {g | g∈P ∧ ‖g‖=1}

/-- The actual finite-dimensional physical ground sphere is compact,
including the degenerate ground case. -/
theorem ground_sphere_compact (P : Submodule ℝ H) [FiniteDimensional ℝ P] :
    IsCompact (groundUnitSphere P) := by
  letI : ProperSpace P := FiniteDimensional.proper ℝ P
  have hc : IsCompact (Metric.sphere (0:P) 1) := isCompact_sphere _ _
  have h := hc.image (continuous_subtype_val : Continuous (fun x : P => (x:H)))
  convert h using 1
  ext x
  simp only [groundUnitSphere,mem_setOf_eq,mem_image,Metric.mem_sphere,dist_zero_right]
  constructor
  · rintro ⟨hm,hn⟩
    exact ⟨⟨x,hm⟩,hn,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩

/-- Strict separation from the actual closed one-signed phase cone.
No uniqueness of the ground vector is needed. -/
theorem compact_ground_cone_separation (P : Submodule ℝ H) [FiniteDimensional ℝ P]
    (C : Set H) (hCc : IsClosed C) (hCne : C.Nonempty)
    (hdis : ∀ g∈groundUnitSphere P, g∉C) :
    ∃ d>0, ∀ g∈groundUnitSphere P, ∀ u∈C, d≤‖g-u‖ := by
  have h := (ground_sphere_compact P).exists_forall_le'
    ((Metric.continuous_infDist_pt C).continuousOn)
    (fun g hg => (hCc.notMem_iff_infDist_pos hCne).mp (hdis g hg))
  obtain ⟨d,hd,hbound⟩ := h
  use d,hd
  intro g hg u hu
  exact (hbound g hg).trans (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hu)

/-- The exact Eq.(4) geometric bound on the component off the ground
subspace, using the actual orthogonal projection and phase-cone scaling. -/
theorem actual_ground_projection_bound (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (C : Set H) (d : ℝ) (hd : 0<d)
    (hscale : ∀ (r:ℝ), 0≤r → ∀ u∈C, r • u∈C)
    (hsep : ∀ g∈groundUnitSphere P, ∀ u∈C, d≤‖g-u‖)
    (u : H) (hu : u∈C) (hn : ‖u‖=1) :
    d^2/(1+d^2) ≤ ‖u-P.starProjection u‖^2 := by
  let p := P.starProjection u
  have hp0 : 0≤‖p‖ := norm_nonneg _
  have hdecomp : 1 = ‖u-p‖^2+‖p‖^2 := by
    have h := P.orthogonalProjectionFn_norm_sq u
    rw [P.orthogonalProjectionFn_eq, P.coe_orthogonalProjection_apply, hn] at h
    simpa [p,pow_two] using h
  have hdproj : d*‖p‖≤‖u-p‖ := by
    by_cases hp : ‖p‖=0
    · simp [hp]
    have hpp : 0<‖p‖ := lt_of_le_of_ne hp0 (Ne.symm hp)
    let g := (‖p‖)⁻¹ • p
    let v := (‖p‖)⁻¹ • u
    have hg : g∈groundUnitSphere P := by
      refine ⟨P.smul_mem _ (P.starProjection_apply_mem u),?_⟩
      dsimp [g]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpp),inv_mul_cancel₀ hp]
    have hv : v∈C := hscale _ (inv_nonneg.mpr hp0) u hu
    have h := hsep g hg v hv
    have he : ‖g-v‖=‖u-p‖/‖p‖ := by
      dsimp [g,v]
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpp),norm_sub_rev]
      ring
    rw [he] at h
    exact (le_div_iff₀ hpp).mp h
  have hs : d^2*‖p‖^2≤‖u-p‖^2 := by
    have hdn : 0≤d*‖p‖ := mul_nonneg hd.le hp0
    nlinarith [mul_nonneg (sub_nonneg.mpr hdproj) (add_nonneg hdn (norm_nonneg (u-p)))]
  change d^2/(1+d^2) ≤ ‖u-p‖^2
  apply (div_le_iff₀ (by positivity : 0<1+d^2)).mpr
  nlinarith only [hs,hdecomp,
    show d^2=d^2*‖u-p‖^2+d^2*‖p‖^2 by rw [← mul_add, ← hdecomp, mul_one]]

/-- Eq.(4): strict energy penalty above an isolated physical ground
energy from the closed, positively homogeneous state restriction. -/
theorem actual_uniform_ground_energy_gap (P : Submodule ℝ H)
    [P.HasOrthogonalProjection] [FiniteDimensional ℝ P]
    (C : Set H) (hCc : IsClosed C) (hCne : C.Nonempty)
    (hscale : ∀ (r:ℝ), 0≤r → ∀ u∈C,r • u∈C)
    (hdis : ∀ g∈groundUnitSphere P,g∉C)
    (Q : H → ℝ) (E Δ : ℝ) (hΔ : 0<Δ)
    (hspec : ∀ u∈C, ‖u‖=1 → Δ*‖u-P.starProjection u‖^2≤Q u-E) :
    ∃ ε>0, ∀ u∈C, ‖u‖=1 → E+ε≤Q u := by
  obtain ⟨d,hd,hsep⟩ := compact_ground_cone_separation P C hCc hCne hdis
  let ε := Δ*d^2/(1+d^2)
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro u hu hn
  have h := actual_ground_projection_bound P C d hd hscale hsep u hu hn
  have h' := mul_le_mul_of_nonneg_left h hΔ.le
  have hh := hspec u hu hn
  unfold ε
  rw [← mul_div_assoc] at h'
  linarith

/-- The equal-radius wall orientation flips under swapping the two actual
up-spin labels. Its signed-modulus function is antisymmetric and one-signed
in the distinguished coordinate, the exact physical direction of the
fixed-node contradiction. -/
def lithiumWall (y z : ℝ) := y^2-z^2

theorem lithium_wall_swap (y z : ℝ) : lithiumWall z y = -lithiumWall y z := by
  unfold lithiumWall
  ring

def wallSign (F : ℝ) : ℝ := if 0<F then 1 else if F<0 then -1 else 0

theorem wallSign_neg (F : ℝ) : wallSign (-F) = -wallSign F := by
  rcases lt_trichotomy F 0 with h|h|h
  · simp [wallSign, h, not_lt_of_ge h.le, neg_pos.mpr h]
  · simp [wallSign,h]
  · simp [wallSign,h,not_lt_of_ge h.le,neg_neg_of_pos h]

theorem signed_modulus_swap (F v v' : ℝ) (hv : v' = -v) :
    wallSign (-F)*|v'|= -(wallSign F*|v|) := by
  rw [hv,abs_neg,wallSign_neg,neg_mul]

theorem signed_modulus_one_signed (F v : ℝ) :
    (0≤wallSign F → 0≤wallSign F*|v|) ∧
    (wallSign F≤0 → wallSign F*|v|≤0) := by
  exact ⟨fun h => mul_nonneg h (abs_nonneg _),fun h => mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg _)⟩

#print axioms LithiumCoulomb.ground_sphere_compact
#print axioms LithiumCoulomb.compact_ground_cone_separation
#print axioms LithiumCoulomb.actual_ground_projection_bound
#print axioms LithiumCoulomb.actual_uniform_ground_energy_gap
#print axioms LithiumCoulomb.lithium_wall_swap
#print axioms LithiumCoulomb.signed_modulus_swap
#print axioms LithiumCoulomb.signed_modulus_one_signed
end LithiumCoulomb
