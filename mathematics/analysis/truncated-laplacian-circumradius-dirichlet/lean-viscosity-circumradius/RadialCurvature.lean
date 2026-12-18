import SineRay
import Contact
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rayQuad (r p t s : ℝ) : ℝ := r^2 + 2*p*(s-t) + (s-t)^2
theorem rayQuad_deriv (r p t s : ℝ) :
    HasDerivAt (rayQuad r p t) (2*p + 2*(s-t)) s := by
  have h := (hasDerivAt_id s).sub_const t
  convert ((h.const_mul (2*p)).add (h.pow 2)).const_add (r^2) using 1
  · ext z; simp [rayQuad]; ring
  · simp

theorem norm_ray_sq {v e : V} (he : ‖e‖=1) (s t : ℝ) :
    ‖v+(s-t) • e‖^2 = rayQuad ‖v‖ (axis e v) t s := by
  have he1 : @inner ℝ V _ v e = axis e v := real_inner_comm _ _
  rw [norm_add_sq_real,real_inner_smul_right,he1,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
  unfold rayQuad
  ring

theorem cosine_ray_curvature_off_center {v e : V} (he : ‖e‖=1)
    (hv : v ≠ 0) (k t : ℝ) :
    let r := ‖v‖
    let p := axis e v
    deriv (deriv (fun s : ℝ => Real.cos (k*‖v+(s-t) • e‖))) t =
      -(k^2)*Real.cos (k*r)*(p/r)^2 -
        k*Real.sin (k*r)*(1/r-p^2/r^3) := by
  dsimp
  let r := ‖v‖
  let p := axis e v
  have hr : 0 < r := norm_pos_iff.mpr hv
  let R := fun s => Real.sqrt (rayQuad r p t s)
  have hR : R t = r := by simp [R,rayQuad,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  have hQ : 0 < rayQuad r p t t := by simpa [rayQuad] using pow_pos hr 2
  have hQev : ∀ᶠ s in 𝓝 t, 0 < rayQuad r p t s := by
    have H : Continuous (rayQuad r p t) := by unfold rayQuad; fun_prop
    exact H.continuousAt (lt_mem_nhds hQ)
  have hRp (s) (hs : 0 < rayQuad r p t s) :
      HasDerivAt R ((p+(s-t))/R s) s := by
    have h := (rayQuad_deriv r p t s).sqrt hs.ne'
    convert h using 1
    change (p+(s-t))/R s = (2*p+2*(s-t))/(2*R s)
    ring
  have hline : (fun s : ℝ => Real.cos (k*‖v+(s-t) • e‖)) =
      fun s => Real.cos (k*R s) := by
    funext s
    simp only [R,r,p,← norm_ray_sq he,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [hline]
  have hD : deriv (fun s => Real.cos (k*R s)) =ᶠ[𝓝 t]
      fun s => -Real.sin (k*R s) * (k*((p+(s-t))/R s)) := by
    filter_upwards [hQev] with s hs
    exact ((hRp s hs).const_mul k).cos.deriv
  have hRt : HasDerivAt R (p/r) t := by simpa [hR] using hRp t hQ
  have hDt : HasDerivAt (fun s => -Real.sin (k*R s)) (-Real.cos (k*r)*(k*(p/r))) t := by
    simpa [hR] using (hRt.const_mul k).sin.neg
  have hnumerator : HasDerivAt (fun s : ℝ => p+(s-t)) 1 t :=
    ((hasDerivAt_id t).sub_const t).const_add p
  have hQuot := (hnumerator.div hRt (hR ▸ hr.ne')).const_mul k
  have hFull := (hDt.mul hQuot).congr_of_eventuallyEq hD
  rw [hFull.deriv]
  simp only [Pi.div_apply,hR,sub_self,add_zero,one_mul]
  change _ = -(k^2)*Real.cos (k*r)*(p/r)^2 - k*Real.sin (k*r)*(1/r-p^2/r^3)
  field_simp [hr.ne']
  <;> ring

end
end TruncatedCircumradius
