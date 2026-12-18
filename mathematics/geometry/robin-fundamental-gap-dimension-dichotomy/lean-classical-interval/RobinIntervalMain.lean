import RobinLength

open Real Set Filter Function
open scoped Topology
noncomputable section
namespace RobinInterval

theorem actual_length_modes_simple {D β lam : ℝ} (hD : 0<D) (hβ : 0≤β)
    {u v : ℝ → ℝ} (hu : LengthMode (D/2) β lam u) (hv : LengthMode (D/2) β lam v) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x∈Icc (-D/2) (D/2), u x=c*v x := by
  let a := D/2
  have ha : 0<a := by unfold a; positivity
  have hU := lengthMode_scale ha ha hu
  have hV := lengthMode_scale ha ha hv
  rw [div_self ha.ne'] at hU hV
  have hU' := on_unit.mp hU
  have hV' := on_unit.mp hV
  have hk : 0≤a^2*lam := by
    by_contra! hh
    have H := (mode_nonpositive_only_neumann (mul_nonneg ha.le hβ) hh.le hU').1
    linarith
  obtain ⟨c,hc,he⟩ := classical_modes_proportional hk hU' hV'
  refine ⟨c,hc,fun x hx => ?_⟩
  have hx' : x/a∈interval := by
    constructor
    · apply (le_div_iff₀ ha).mpr
      have H : -a≤x := by simpa [a,neg_div] using hx.1
      simpa using H
    · exact (div_le_iff₀ ha).mpr (by simpa [a] using hx.2)
  have H := he (x/a) hx'
  change u (a*(x/a))=c*v (a*(x/a)) at H
  have H' : a*(x/a)=x := by field_simp
  simpa [H'] using H

/-- The actual classical Robin interval comparison, for every length and
all finite nonnegative parameters, including the Neumann endpoint. -/
theorem actual_robin_interval_comparison {D β β' : ℝ} (hD : 0<D)
    (hβ : 0≤β) (hh : β<β') :
    (IntervalEigenvalue D β (intervalGround D β) ∧
      IntervalEigenvalue D β (intervalFirstExcited D β)) ∧
    (IntervalEigenvalue D β' (intervalGround D β') ∧
      IntervalEigenvalue D β' (intervalFirstExcited D β')) ∧
    actualIntervalGap D β < actualIntervalGap D β' := by
  have hβ' : 0≤β' := hβ.trans hh.le
  have t := actual_interval_first_two hD hβ
  have t' := actual_interval_first_two hD hβ'
  exact ⟨⟨t.1,t.2.1⟩,⟨t'.1,t'.2.1⟩,actual_interval_gap_increasing hD hβ hβ' hh⟩

#print axioms actual_length_modes_simple
#print axioms actual_robin_interval_comparison
end RobinInterval
