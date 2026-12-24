import EHZNormalizedPlanarEllipsePolar
import EHZActualNonsmoothAngularSantalo
open Set
namespace EHZQuarterTurn

/-- Actual scalar normalization of the two capacities under dilation. -/
theorem actual_capacity_normalizing_radius (c cp : ℝ)
    (hc : 0<c) (hcp : 0<cp) (hprod : c*cp=Real.pi^2) :
    let r := Real.sqrt (Real.pi/c)
    0<r ∧ r^2*c=Real.pi ∧ cp/r^2=Real.pi := by
  dsimp
  have hpos : 0<Real.pi/c := div_pos Real.pi_pos hc
  have hs := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos,?_,?_⟩
  · rw [hs]
    field_simp
  · rw [hs]
    apply (div_eq_iff hpos.ne').2
    field_simp
    nlinarith

/-- The two inequalities inherited by every reduction at normalized capacity
saturation force equality in planar Santaló. -/
theorem actual_reduction_areas_saturate (A Aω : ℝ)
    (ha : Real.pi≤A) (hb : Real.pi≤Aω) (hp : A*Aω≤Real.pi^2) :
    A=Real.pi ∧ Aω=Real.pi := by
  constructor
  · apply le_antisymm _ ha
    by_contra! hh
    have hp' := mul_lt_mul_of_pos_right hh Real.pi_pos
    have hq := mul_le_mul_of_nonneg_left hb (Real.pi_pos.le.trans ha)
    nlinarith
  · apply le_antisymm _ hb
    by_contra! hh
    have hp' := mul_lt_mul_of_pos_left hh Real.pi_pos
    have hq := mul_le_mul_of_nonneg_right ha (Real.pi_pos.le.trans hb)
    nlinarith

/-- The two actual contact-coordinate axes of a positive determinant-one
ellipse force its entire quadratic form to be the Euclidean one. -/
theorem normalized_contact_ellipse_identity (a b c : ℝ)
    (ha : 0<a) (hc : 0<c) (hdet : a*c-b^2=1)
    (hx : normalizedEllipseQ a b c 1 0≤1)
    (hy : normalizedEllipseQ a b c 0 1≤1) :
    a=1 ∧ b=0 ∧ c=1 := by
  have hx' : a≤1 := by simpa [normalizedEllipseQ] using hx
  have hy' : c≤1 := by simpa [normalizedEllipseQ] using hy
  have hac : a*c≤1 := calc
    _ ≤ 1*c := mul_le_mul_of_nonneg_right hx' hc.le
    _ ≤ 1 := by simpa using hy'
  have hb : b=0 := by nlinarith [sq_nonneg b]
  have h1 : a*c=1 := by simpa [hb] using hdet
  have ha1 : a=1 := by
    apply le_antisymm hx'
    by_contra! h
    have hm := mul_lt_mul_of_pos_right h hc
    nlinarith
  have hc1 : c=1 := by simpa [ha1] using h1
  exact ⟨ha1,hb,hc1⟩

/-- Equation (3.1) from the greatest-value reconstruction in (2.2) and
the literal determinant-one reduced ellipse gauges. The family index can
be the actual Lagrangian choices; no shared minimizing lift is imposed. -/
theorem actual_contact_plane_from_reconstructed_ellipses {ι : Type*}
    (g : ℝ→ℝ→ℝ) (rg : ι→ℝ→ℝ→ℝ)
    (hNN : ∀ i x y, 0≤rg i x y)
    (hx : ∀ i, rg i 1 0≤1) (hy : ∀ i, rg i 0 1≤1)
    (hell : ∀ i, ∃ a b c : ℝ, 0<a ∧ 0<c ∧ a*c-b^2=1 ∧
      ∀ x y, (rg i x y)^2=normalizedEllipseQ a b c x y)
    (hrec : ∀ x y, IsGreatest (Set.range (fun i : ι => rg i x y)) (g x y)) :
    ∀ x y, g x y=Real.sqrt (x^2+y^2) := by
  have hOne : ∀ i x y, rg i x y=Real.sqrt (x^2+y^2) := by
    intro i x y
    obtain ⟨a,b,c,ha,hc,hdet,hQ⟩ := hell i
    have hx' : normalizedEllipseQ a b c 1 0≤1 := by
      rw [← hQ]
      nlinarith [hNN i 1 0, hx i]
    have hy' : normalizedEllipseQ a b c 0 1≤1 := by
      rw [← hQ]
      nlinarith [hNN i 0 1,hy i]
    obtain ⟨rfl,rfl,rfl⟩ := normalized_contact_ellipse_identity a b c ha hc hdet hx' hy'
    have he : (rg i x y)^2=x^2+y^2 := by
      simpa [normalizedEllipseQ] using hQ x y
    have hs := Real.sq_sqrt (show 0≤x^2+y^2 by positivity)
    nlinarith [hNN i x y,Real.sqrt_nonneg (x^2+y^2)]
  intro x y
  obtain ⟨i,hi⟩ := (hrec x y).1
  exact hi.symm.trans (hOne i x y)

#print axioms EHZQuarterTurn.actual_capacity_normalizing_radius
#print axioms EHZQuarterTurn.actual_reduction_areas_saturate
#print axioms EHZQuarterTurn.normalized_contact_ellipse_identity
#print axioms EHZQuarterTurn.actual_contact_plane_from_reconstructed_ellipses
end EHZQuarterTurn
