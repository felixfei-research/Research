import RobinFirstTwo
import RobinSimple

open Real Set Function
open scoped ContDiff Topology
noncomputable section
namespace RobinInterval

structure LengthMode (a β lam : ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  ode : ∀ x∈Icc (-a) a, deriv (deriv u) x = -lam*u x
  right : deriv u a = -β*u a
  left : deriv u (-a) = β*u (-a)
  nonzero : ∃ x∈Icc (-a) a, u x ≠ 0

def IntervalEigenvalue (D β lam : ℝ) : Prop := ∃ u, LengthMode (D/2) β lam u

theorem deriv_rescaled {u : ℝ → ℝ} (hD : Differentiable ℝ u) (c x : ℝ) :
    deriv (fun y => u (c*y)) x = c*deriv u (c*x) := by
  have H := (((hD (c*x)).hasDerivAt).comp x ((hasDerivAt_id x).const_mul c)).deriv
  simpa [Function.comp_def,mul_comm] using H

theorem deriv2_rescaled {u : ℝ → ℝ} (hD : Differentiable ℝ u)
    (hDD : Differentiable ℝ (deriv u)) (c x : ℝ) :
    deriv (deriv (fun y => u (c*y))) x = c^2*deriv (deriv u) (c*x) := by
  rw [funext (deriv_rescaled hD c)]
  have H := ((((hDD (c*x)).hasDerivAt).comp x ((hasDerivAt_id x).const_mul c)).const_mul c).deriv
  change deriv (fun y => c*deriv u (c*y)) x = _ at H
  rw [H]
  ring

theorem lengthMode_scale {a c β lam : ℝ} (ha : 0<a) (hc : 0<c)
    {u : ℝ → ℝ} (hu : LengthMode a β lam u) :
    LengthMode (a/c) (c*β) (c^2*lam) (fun x => u (c*x)) := by
  have ⟨hD,hDD⟩ := C2_derivatives hu.smooth
  have hA : c*(a/c)=a := by field_simp
  have hB : c*(-(a/c))= -a := by rw [mul_neg,hA]
  refine ⟨hu.smooth.comp (contDiff_const.mul contDiff_id),?_,?_,?_,?_⟩
  · intro x hx
    have hx' : c*x ∈ Icc (-a) a := by
      constructor
      · rw [← hB]; exact mul_le_mul_of_nonneg_left hx.1 hc.le
      · rw [← hA]; exact mul_le_mul_of_nonneg_left hx.2 hc.le
    rw [deriv2_rescaled hD hDD,hu.ode _ hx']
    ring
  · rw [deriv_rescaled hD,hA,hu.right]; ring
  · rw [deriv_rescaled hD,hB,hu.left]; ring
  · obtain ⟨x,hx,hn⟩ := hu.nonzero
    refine ⟨x/c,?_ ,?_⟩
    · rw [← neg_div]
      exact ⟨div_le_div_of_nonneg_right hx.1 hc.le,div_le_div_of_nonneg_right hx.2 hc.le⟩
    · have HE : c*(x/c)=x := by field_simp
      simpa [HE] using hn

theorem on_unit {η lam : ℝ} {u : ℝ → ℝ} :
    LengthMode 1 η lam u ↔ ClassicalMode η lam u := by
  constructor
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩

theorem actual_interval_eigenvalue_iff {D β lam : ℝ} (hD : 0<D) :
    IntervalEigenvalue D β lam ↔ ClassicalEigenvalue ((D/2)*β) ((D/2)^2*lam) := by
  let a := D/2
  have ha : 0<a := by unfold a; positivity
  constructor
  · rintro ⟨u,hu⟩
    have h := lengthMode_scale ha ha hu
    rw [div_self ha.ne'] at h
    exact ⟨_,on_unit.mp h⟩
  · rintro ⟨u,hu⟩
    have h := lengthMode_scale (by norm_num : (0:ℝ)<1) (inv_pos.mpr ha) (on_unit.mpr hu)
    have hA : (1:ℝ)/a⁻¹=a := by simp
    have hB : a⁻¹*(a*β)=β := by field_simp
    have hC : a⁻¹^2*(a^2*lam)=lam := by field_simp
    change LengthMode (1/a⁻¹) (a⁻¹*(a*β)) (a⁻¹^2*(a^2*lam)) _ at h
    rw [hA,hB,hC] at h
    exact ⟨_,h⟩

def intervalGround (D β : ℝ) := (evenRoot ((D/2)*β))^2/(D/2)^2
def intervalFirstExcited (D β : ℝ) := (oddRoot ((D/2)*β))^2/(D/2)^2
def actualIntervalGap (D β : ℝ) := intervalFirstExcited D β - intervalGround D β

theorem interval_classical_gap_formula {D : ℝ} (hD : 0<D) (β : ℝ) :
    actualIntervalGap D β = gap ((D/2)*β)/(D/2)^2 := by
  simp [actualIntervalGap,intervalFirstExcited,intervalGround,gap,sub_div]

theorem actual_interval_gap_increasing {D : ℝ} (hD : 0<D) :
    StrictMonoOn (actualIntervalGap D) (Ici 0) := by
  intro β hβ γ hγ hlt
  rw [interval_classical_gap_formula hD,interval_classical_gap_formula hD]
  have hA : 0<D/2 := by positivity
  exact div_lt_div_of_pos_right (gap_strictMono
    (show (D/2)*β ∈ Ici 0 from mul_nonneg hA.le hβ)
    (show (D/2)*γ ∈ Ici 0 from mul_nonneg hA.le hγ)
    (mul_lt_mul_of_pos_left hlt hA)) (by positivity)

theorem actual_interval_gap_neumann {D : ℝ} (hD : 0<D) :
    actualIntervalGap D 0 = π^2/D^2 := by
  rw [interval_classical_gap_formula hD,mul_zero,gap_zero]
  field_simp
  <;> ring

theorem actual_interval_first_two {D β : ℝ} (hD : 0<D) (hβ : 0≤β) :
    IntervalEigenvalue D β (intervalGround D β) ∧
    IntervalEigenvalue D β (intervalFirstExcited D β) ∧
    intervalGround D β < intervalFirstExcited D β ∧
      ∀ lam ≤ intervalFirstExcited D β, IntervalEigenvalue D β lam →
        lam=intervalGround D β ∨ lam=intervalFirstExcited D β := by
  let a := D/2
  have ha : 0<a := by unfold a; positivity
  have hA : 0<a^2 := by positivity
  obtain T := actual_first_two_classical (mul_nonneg ha.le hβ)
  have hground : a^2*intervalGround D β=(evenRoot (a*β))^2 := by
    change a^2*((evenRoot (a*β))^2/a^2)=_
    field_simp
  have hexc : a^2*intervalFirstExcited D β=(oddRoot (a*β))^2 := by
    change a^2*((oddRoot (a*β))^2/a^2)=_
    field_simp
  refine ⟨(actual_interval_eigenvalue_iff hD).mpr (hground.symm ▸ T.first),
    (actual_interval_eigenvalue_iff hD).mpr (hexc.symm ▸ T.second),?_,?_⟩
  · exact div_lt_div_of_pos_right T.order hA
  · intro lam hLam hmode
    have hM := (actual_interval_eigenvalue_iff hD).mp hmode
    have hLam' : a^2*lam≤(oddRoot (a*β))^2 := hexc ▸ mul_le_mul_of_nonneg_left hLam hA.le
    rcases T.no_extra _ hLam' hM with h|h
    · exact Or.inl (mul_left_cancel₀ hA.ne' (h.trans hground.symm))
    · exact Or.inr (mul_left_cancel₀ hA.ne' (h.trans hexc.symm))

#print axioms actual_interval_first_two
#print axioms actual_interval_gap_increasing
#print axioms actual_interval_gap_neumann
end RobinInterval
