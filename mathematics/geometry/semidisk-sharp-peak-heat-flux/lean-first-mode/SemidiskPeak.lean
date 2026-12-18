import SemidiskNormalization

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped ContDiff Topology

def normalizedMode (k j : ℝ) (p : Point) := mode k p / normFactor k j

theorem normalized_mode_mass_one {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) :
    (∫ z in domain (j/k), (normalizedMode k j z)^2) = 1 := by
  have hM := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  simp_rw [normalizedMode, div_pow, div_eq_mul_inv]
  rw [integral_mul_const]
  change (∫ z in domain (j/k), (mode k z)^2) * _ = _
  rw [norm_model_exact hk hj hz]
  exact mul_inv_cancel₀ (pow_ne_zero _ hM.ne')

theorem actual_boundary_normal_peak {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) :
    let M := normFactor k j
    (HasDerivAt (fun t => normalizedMode k j (0,t)) (k/(2*M)) 0) ∧
    (∀ x : ℝ, ∃ g : ℝ, HasDerivAt (fun t => normalizedMode k j (x,t)) g 0 ∧ |g| ≤ k/(2*M)) ∧
    (∀ p : Point, radius p=j/k → ∃ g : ℝ, HasDerivAt
      (fun t => normalizedMode k j ((1-t/(j/k))*p.1,(1-t/(j/k))*p.2)) g 0 ∧
      |g| ≤ k/(2*M)) ∧
    (k/(2*M))/k^2 = 1/(Real.sqrt Real.pi*j*|j0 j|) := by
  let M := normFactor k j
  have hJ := j0_nonzero_at_firstRoot hj hz hFirst
  have hM := normFactor_pos hk hj hJ
  have E : k/2/M = k/(2*M) := by field_simp
  refine ⟨?_,?_,?_,?_⟩
  · rw [← E]
    exact (flat_midpoint_deriv k).div_const _
  · intro x
    by_cases hx : x=0
    · subst x
      refine ⟨k/2/M,(flat_midpoint_deriv k).div_const _,?_⟩
      rw [E,abs_of_pos]
      exact div_pos hk (mul_pos (by norm_num) hM)
    · refine ⟨(j1 (k*|x|)/|x|)/M,(flat_trace_deriv k x hx).div_const _,?_⟩
      rw [← E,abs_div,abs_of_pos hM]
      exact div_le_div_of_nonneg_right (raw_peak_flat_le hk x hx) hM.le
  · intro p hp
    let R := j/k
    have hR : 0<R := div_pos hj hk
    refine ⟨(-k*j1p (k*R)*p.2/R)/M,(arcTrace_deriv hR hp).div_const _,?_⟩
    rw [← E,abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right (raw_peak_arc_le hk hR hp) hM.le
  · unfold normFactor
    have hPi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hPi,hJ]

#print axioms actual_boundary_normal_peak
