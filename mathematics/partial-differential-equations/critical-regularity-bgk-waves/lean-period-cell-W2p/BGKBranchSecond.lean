import BGKProfileConvergence

noncomputable section
namespace BGKEnergyOrbit
open Filter Set
open scoped Topology SchwartzMap

def branchDD (g : ℝ → ℝ) (s z : ℝ) :=
  if z≤0 then 0 else
    deriv (deriv g) (s*Real.sqrt (2*z)) * s^2 / (2*z)
      - deriv g (s*Real.sqrt (2*z)) * s / (Real.sqrt (2*z))^3

theorem branchD_vanish_near_plateau {g : ℝ → ℝ} {q s z : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hs : |s|=1) (hz : z<q^2/2) :
    branchD g s z=0 ∧ branchDD g s z=0 := by
  let w := s*Real.sqrt (2*z)
  have hw : |w|<q := by
    rw [show |w|=Real.sqrt (2*z) by simp [w,abs_mul,hs,abs_of_nonneg (Real.sqrt_nonneg _)]]
    exact (Real.sqrt_lt' hq).2 (by linarith)
  have hd : deriv g w = 0 := flat_derivative_zero hf hw
  have hdd : deriv (deriv g) w = 0 := by
    have he : deriv g =ᶠ[𝓝 w] (fun _ => (0:ℝ)) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with x hx
      exact flat_derivative_zero hf hx
    exact ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq he).deriv
  by_cases hz0 : z≤0
  · simp [branchD,branchDD,hz0]
  · simp only [branchD,branchDD,if_neg hz0]
    change deriv g w * s / _ = 0 ∧ deriv (deriv g) w * s^2 / _ - deriv g w*s/_ = 0
    simp [hd,hdd]

theorem branch_second_derivative (g : 𝓢(ℝ,ℝ)) {q s : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hs : |s|=1) (z : ℝ) :
    HasDerivAt (branchD g s) (branchDD g s z) z := by
  by_cases hz : z≤0
  · have hz' : z < q^2/2 := by nlinarith [sq_pos_of_pos hq]
    have hnear : branchD g s =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hz'] with x hx
      exact (branchD_vanish_near_plateau hq hf hs hx).1
    simpa [(branchD_vanish_near_plateau hq hf hs hz').2] using
      (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hnear
  · have hp : 0<2*z := by linarith
    let r := fun x : ℝ => Real.sqrt (2*x)
    have hr : HasDerivAt r (1/r z) z := by
      have E := ((hasDerivAt_id z).const_mul (2:ℝ)).sqrt hp.ne'
      convert E using 1
      simp only [id_eq,mul_one,r]
      field_simp
    have hg : Differentiable ℝ (deriv (g:ℝ→ℝ)) :=
      ContDiff.differentiable_deriv_two (g.smooth 2)
    have H := ((hg (s*r z)).hasDerivAt.comp z (hr.const_mul s)).const_mul s
    have Q := H.div hr (Real.sqrt_pos.2 hp).ne'
    have Eq : branchD g s =ᶠ[𝓝 z] fun t => deriv g (s*r t)*s/r t := by
      filter_upwards [Ioi_mem_nhds (show 0<z by linarith)] with y hy
      simp [branchD,not_le.mpr (show 0<y from hy),r,mul_comm]
    have Eq' : branchD g s =ᶠ[𝓝 z]
        (fun y => s * (deriv g ∘ fun y => s*r y) y) / r :=
      Eq.mono fun t h => by simpa [Function.comp_def,mul_comm] using h
    have Q' := Q.congr_of_eventuallyEq Eq'
    rw [branchDD,if_neg hz]
    convert Q' using 1
    have hR : r z ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hR2 : (r z)^2=2*z := Real.sq_sqrt hp.le
    change _ = _ at *
    rw [←hR2]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (show 0<r z from Real.sqrt_pos.2 hp)]
    simp only [Function.comp_def]
    field_simp
end BGKEnergyOrbit
