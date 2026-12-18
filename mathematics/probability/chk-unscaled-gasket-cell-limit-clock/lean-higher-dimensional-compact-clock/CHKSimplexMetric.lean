import CHKCapacityGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace CHKClock
open WithLp

noncomputable def simplexCoordinate {d : ℕ} (v : ConeNode d) :
    EuclideanSpace ℝ (Option (Fin d)) :=
  (Real.sqrt 2)⁻¹ • WithLp.toLp 2 (fun i : Option (Fin d) =>i.elim (height v:ℝ) (fun j=>(v j:ℝ)))

theorem simplex_metric_sq {d : ℕ} (v w : ConeNode d) :
    ‖simplexCoordinate v-simplexCoordinate w‖^2=displacementSq v w := by
  unfold simplexCoordinate displacementSq
  rw [←smul_sub,norm_smul,mul_pow,EuclideanSpace.norm_sq_eq]
  simp only [norm_inv,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Fintype.sum_option,PiLp.sub_apply,
    PiLp.toLp_apply,Option.elim_none,Option.elim_some,sq_abs]
  ring

theorem simplex_zero {d : ℕ} : simplexCoordinate (0 : ConeNode d)=0 := by
  ext i
  cases i <;> simp [simplexCoordinate,height]

noncomputable def radial {d : ℕ} (v : ConeNode d) : ℝ := ‖simplexCoordinate v‖

theorem radius_sq {d : ℕ} (v : ConeNode d) : radial v^2=radialSq v := by
  simpa only [radial,radialSq,simplex_zero,sub_zero] using simplex_metric_sq v (0 : ConeNode d)

theorem unit_near_radius {d : ℕ} (u v : ConeNode d) (huv : displacementSq u v=1) :
    radial u ≤ radial v + 1 := by
  have h := simplex_metric_sq u v
  rw [huv] at h
  have hd : ‖simplexCoordinate u-simplexCoordinate v‖=1 := by
    nlinarith [norm_nonneg (simplexCoordinate u-simplexCoordinate v)]
  have htri := norm_add_le (simplexCoordinate u-simplexCoordinate v) (simplexCoordinate v)
  rw [sub_add_cancel,hd,add_comm] at htri
  exact htri

end CHKClock
