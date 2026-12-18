import RobinBranches

open Real Set Filter Function
open scoped Topology
noncomputable section
namespace RobinInterval

def gap (η : ℝ) : ℝ := (oddRoot η)^2-(evenRoot η)^2

theorem evenCurve_derivative_at_root {η r : ℝ} (hr : r∈Ioo 0 (π/2)) (he : evenCurve r=η) :
    HasDerivAt evenCurve ((r^2+η+η^2)/r) r := by
  have hc := cos_pos_of_mem_Ioo (show r ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩)
  have H := evenCurve_hasDerivAt hc.ne'
  convert H using 1
  unfold evenCurve at he
  rw [← he]
  have ht : tan r^2+1 = 1/(cos r)^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp [hc.ne']
    nlinarith [sin_sq_add_cos_sq r]
  rw [show r/(cos r)^2 = r*(1/(cos r)^2) by ring,← ht]
  field_simp [hr.1.ne']
  <;> ring

theorem oddCurve_derivative_at_root {η r : ℝ} (hr : r∈Ioo (π/2) π) (he : oddCurve r=η) :
    HasDerivAt oddCurve ((r^2+η+η^2)/r) r := by
  have rP : 0<r := by linarith [Real.pi_pos,hr.1]
  have hc := sin_pos_of_pos_of_lt_pi rP hr.2
  have H := oddCurve_hasDerivAt hc.ne'
  convert H using 1
  unfold oddCurve at he
  rw [← he]
  field_simp [hc.ne',rP.ne']
  nlinarith only [congrArg (fun x : ℝ => r*x) (sin_sq_add_cos_sq r)]

theorem evenBranchSq_deriv {η : ℝ} (hη : 0<η) :
    HasDerivAt (fun x => (evenRoot x)^2)
      (2*(evenRoot η)^2/((evenRoot η)^2+η+η^2)) η := by
  obtain ⟨hI,hE⟩ := evenRoot_pos_spec hη
  have hD := evenCurve_derivative_at_root hI hE
  have hden : 0<(evenRoot η)^2+η+η^2 := by positivity
  have hloc : ∀ᶠ x in 𝓝 η, evenCurve (evenRoot x)=x :=
    (lt_mem_nhds hη).mono (fun _ hx => (evenRoot_pos_spec hx).2)
  have hInv := HasDerivAt.of_local_left_inverse (evenRoot_continuousAt η hη) hD
    (div_pos hden hI.1).ne' hloc
  convert hInv.pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, inv_div]
  ring

theorem oddBranchSq_deriv {η : ℝ} (hη : 0<η) :
    HasDerivAt (fun x => (oddRoot x)^2)
      (2*(oddRoot η)^2/((oddRoot η)^2+η+η^2)) η := by
  obtain ⟨hI,hE⟩ := oddRoot_pos_spec hη
  have rP : 0<oddRoot η := by linarith [Real.pi_pos,hI.1]
  have hD := oddCurve_derivative_at_root hI hE
  have hden : 0<(oddRoot η)^2+η+η^2 := by positivity
  have hloc : ∀ᶠ x in 𝓝 η, oddCurve (oddRoot x)=x :=
    (lt_mem_nhds hη).mono (fun _ hx => (oddRoot_pos_spec hx).2)
  have hInv := HasDerivAt.of_local_left_inverse (oddRoot_continuousAt η hη) hD
    (div_pos hden rP).ne' hloc
  convert hInv.pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, inv_div]
  ring

theorem gap_strictMono : StrictMonoOn gap (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro η hη
    rcases eq_or_lt_of_le (mem_Ici.mp hη) with he|hh
    · subst η
      exact ((oddRoot_continuousAt_zero.pow 2).sub (evenRoot_continuousAt_zero.pow 2)).continuousWithinAt
    · exact (((oddRoot_continuousAt η hh).pow 2).sub ((evenRoot_continuousAt η hh).pow 2)).continuousWithinAt
  · intro η hη
    rw [interior_Ici] at hη
    have hpη : 0<η := hη
    have hi := (oddRoot_pos_spec hη).1
    have he := (evenRoot_pos_spec hη).1
    have hlt : (evenRoot η)^2<(oddRoot η)^2 :=
      pow_lt_pow_left₀ (he.2.trans hi.1) he.1.le (by norm_num)
    have Ho := oddBranchSq_deriv hη
    have He := evenBranchSq_deriv hη
    have H := (Ho.sub He).deriv
    change deriv gap η = _ at H
    rw [H,sub_pos]
    have hD0 : 0<(evenRoot η)^2+η+η^2 := by positivity
    have hD1 : 0<(oddRoot η)^2+η+η^2 := by positivity
    apply (div_lt_div_iff₀ hD0 hD1).mpr
    nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0<η+η^2 by positivity)]

theorem gap_zero : gap 0 = (π/2)^2 := by simp [gap,oddRoot_zero,evenRoot_zero]

#print axioms gap_strictMono
#print axioms gap_zero
end RobinInterval
