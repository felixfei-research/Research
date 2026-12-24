import IDLARandomFilledCore
open Finset
noncomputable section
namespace IDLAPositiveAxis

/-- The exact penalized radial functional (18), using actual vertical
coordinate and the radius of lattice sites. -/
def penalizedRadius (m W rad vert : ℝ) :=
    rad-(m/(8*W))*|vert|

/-- The selected thick-point center is constrained to the same corridor
using the genuine maximizer against an occupied ray site. -/
theorem actual_outer_selection {X : Type*} (A : Finset X) (rad vert : X→ℝ)
    (zstar ray : X) (m W j Rmax : ℝ)
    (hm : 0<m) (hW : 0<W) (hRay : ray∈A)
    (hVert : vert ray=0) (hRad : rad ray=j)
    (hmax : ∀ z∈A, penalizedRadius m W (rad z) (vert z)≤
      penalizedRadius m W (rad zstar) (vert zstar))
    (hUpper : rad zstar≤Rmax) :
    j≤rad zstar ∧ |vert zstar|≤8*W*(Rmax-j)/m := by
  have hp := hmax ray hRay
  unfold penalizedRadius at hp
  rw [hVert,abs_zero,mul_zero,sub_zero,hRad] at hp
  have hc : 0<m/(8*W) := by positivity
  constructor
  · linarith [mul_nonneg hc.le (abs_nonneg (vert zstar))]
  · have h1 : (m/(8*W))*|vert zstar|≤Rmax-j := by linarith
    have h2 := (div_le_iff₀ (by positivity : 0<8*W)).mp
      (show m*|vert zstar|/(8*W)≤Rmax-j by
        rw [div_mul_eq_mul_div] at h1
        exact h1)
    apply (le_div_iff₀ hm).mpr
    nlinarith

/-- A nearby pause would force a preceding occupied site whose penalized
radius strictly exceeds the selected maximal site. These are precisely
the radius and coordinate bounds derived from the metric-grid inner
domain and closest-lattice pole in Section 6. -/
theorem near_pause_exceeds_maximum (radStar radU vertStar vertU m W E : ℝ)
    (hm : 0<m) (hW : 0<W) (hmW : m≤W)
    (hE : 0≤E) (hsmall : E≤m/16)
    (hrad : radU≥radStar+m/2-E)
    (hvert : |vertU-vertStar|≤W+m/2+E) :
    penalizedRadius m W radStar vertStar <
      penalizedRadius m W radU vertU := by
  have hratio : 0≤m/(8*W) := by positivity
  have hdiff : |vertU|-|vertStar|≤W+m/2+E := by
    have ht := abs_sub_abs_le_abs_sub vertU vertStar
    exact ht.trans hvert
  have hcoord : W+m/2+E≤(25/16)*W := by linarith
  have hmul := mul_le_mul_of_nonneg_left (hdiff.trans hcoord) hratio
  have hcancel : (m/(8*W))*((25/16)*W)=25*m/128 := by field_simp; ring
  rw [hcancel] at hmul
  unfold penalizedRadius
  nlinarith only [hrad,hsmall,hmul,hm]

/-- On the actual selected center no preceding occupied site satisfying
the near-pause inequalities can exist, deterministically for all sites. -/
theorem no_near_paused_predecessor {X : Type*} (A : Finset X)
    (rad vert : X→ℝ) (zstar : X) (m W E : ℝ)
    (hm : 0<m) (hW : 0<W) (hmW : m≤W)
    (hE : 0≤E) (hsmall : E≤m/16)
    (hmax : ∀ z∈A, penalizedRadius m W (rad z) (vert z)≤
      penalizedRadius m W (rad zstar) (vert zstar)) :
    ¬∃ u∈A, rad u≥rad zstar+m/2-E ∧ |vert u-vert zstar|≤W+m/2+E := by
  rintro ⟨u,hu,hr,hv⟩
  exact (not_lt_of_ge (hmax u hu))
    (near_pause_exceeds_maximum (rad zstar) (rad u) (vert zstar) (vert u) m W E hm hW hmW hE hsmall hr hv)

/-- A vacant pole inside the self-consistent random filled radius gives
a contradiction between the common field and the actual vacancy bound. -/
theorem vacancy_inside_random_core_impossible (r Z ρ ν s eps E M : ℝ)
    (hs : 0<s) (hν : eps*s+E<Real.pi*ν*s)
    (hρ : ρ≤r+Z/Real.pi-ν*s)
    (hclose : |M-Z|≤eps*s)
    (hVacant : M≤Real.pi*(ρ-r)+E) : False := by
  have hp := Real.pi_pos
  have hc := mul_le_mul_of_nonneg_left hρ hp.le
  have hscale : Real.pi*(Z/Real.pi)=Z := by field_simp
  have hM := (abs_le.mp hclose).1
  nlinarith only [hc,hscale,hM,hVacant,hν]

/-- For b=r+Z/π−νs, the occupied bump at scale m=δs contradicts the
common-field estimate using Eq.(20). Unlike a deterministic nominal
radius this is the same realization of Z in both inequalities. -/
theorem outer_bump_random_core_impossible (r Z ν s δ c eps E b M : ℝ)
    (hs : 0<s) (hB : b=r+Z/Real.pi-ν*s)
    (hgap : Real.pi*ν*s+2*eps*s+E<c*δ*s)
    (hclose : |M-Z|≤eps*s)
    (hOuter : Real.pi*(b-r)+c*δ*s-eps*s-E≤M) : False := by
  rw [hB] at hOuter
  have hscale : Real.pi*(Z/Real.pi)=Z := by field_simp [Real.pi_ne_zero]
  have hM := (abs_le.mp hclose).2
  nlinarith only [hscale,hM,hOuter,hgap]

/-- J is the first vacancy: all earlier positive axis points are occupied.
R is the last occupant. This gives the actual deterministic J≤R+1. -/
theorem actual_axis_order (J R : ℕ) (hJ : 1≤J)
    (A : Finset ℕ) (hBefore : ∀ j, 1≤j → j<J → j∈A)
    (hLast : ∀ j∈A,j≤R) : J≤R+1 := by
  by_contra! h
  exact (Nat.not_lt_of_ge (hLast (R+1) (hBefore (R+1) (by omega) h))) (by omega)

/-- Once inner and outer tests bracket the same random center, both
coordinates lie in the same interval, up to the one lattice step. -/
theorem actual_pair_common_center (J R center δ s : ℝ)
    (hδ : 0≤δ) (hs : 0<s)
    (hJ : center-δ*s≤J) (hR : R≤center+δ*s) (horder : J≤R+1) :
    |J-center|≤δ*s+1 ∧ |R-center|≤δ*s+1 := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Variance constant resulting from the genuine reference field
variance π/2 under conversion by the random radius shift Z/π. -/
theorem actual_ray_variance_constant : (Real.pi/2)/(Real.pi^2)=1/(2*Real.pi) := by
  field_simp [Real.pi_ne_zero]

#print axioms actual_outer_selection
#print axioms near_pause_exceeds_maximum
#print axioms no_near_paused_predecessor
#print axioms vacancy_inside_random_core_impossible
#print axioms outer_bump_random_core_impossible
#print axioms actual_axis_order
#print axioms actual_pair_common_center
#print axioms actual_ray_variance_constant
end IDLAPositiveAxis

