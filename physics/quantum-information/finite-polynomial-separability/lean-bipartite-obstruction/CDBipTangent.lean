import CDBipJets

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

private theorem hSqrt (a : ℝ) :
    Tendsto (fun w : ℝ => (1 + signedSqrt (-1) a w) / w) (𝓝[≠] 0) (𝓝 (-a/2)) := by
  have h := (signedSqrt_deriv (-1) a).const_add 1
  have hh : HasDerivAt (fun w=>1 + signedSqrt (-1) a w) (-a/2) 0 := by
    convert h using 1 <;> ring
  convert (hasDerivAt_iff_tendsto_slope.mp hh) using 1
  ext w
  simp [slope_def_field, signedSqrt_zero, div_eq_mul_inv, mul_comm]

private theorem hPos (a : ℝ) : Tendsto (fun w=>1+signedSqrt 1 a w) (𝓝[≠] 0) (𝓝 2) := by
  have h := ((signedSqrt_deriv 1 a).const_add 1).continuousAt.continuousWithinAt (s := {0}ᶜ)
  norm_num [ContinuousWithinAt,signedSqrt_zero] at h ⊢
  exact h

private theorem hLast (sx sy sz t : ℝ) :
    Tendsto (fun w=>signedSqrt sx 1 w+signedSqrt sy t w+signedSqrt sz (-1-t) w-1)
      (𝓝[≠] 0) (𝓝 (sx+sy+sz-1)) := by
  have h := (((signedSqrt_deriv sx 1).add (signedSqrt_deriv sy t)).add
    (signedSqrt_deriv sz (-1-t))).sub_const 1
  simpa [ContinuousWithinAt,signedSqrt_zero] using h.continuousAt.continuousWithinAt

theorem first_corner_tangent (t : ℝ) :
    Tendsto (fun w => H (signedSqrt (-1) 1 w) (signedSqrt (-1) t w)
      (signedSqrt 1 (-1-t) w) / w^2) (𝓝[≠] 0) (𝓝 (-t)) := by
  have h := (((hSqrt 1).mul (hSqrt t)).mul (hPos (-1-t))).mul (hLast (-1) (-1) 1 t)
  have hh : (-1/2:ℝ)*(-t/2)*2*(-1 + -1 + 1 -1) = -t := by ring
  rw [hh] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w≠0 := hw
  unfold H
  field_simp
  <;> ring

theorem second_corner_tangent (t : ℝ) :
    Tendsto (fun w => H (signedSqrt 1 1 w) (signedSqrt (-1) t w)
      (signedSqrt (-1) (-1-t) w) / w^2) (𝓝[≠] 0) (𝓝 (t*(1+t))) := by
  have h := (((hPos 1).mul (hSqrt t)).mul (hSqrt (-1-t))).mul (hLast 1 (-1) (-1) t)
  have hh : (2:ℝ)*(-t/2)*(-(-1-t)/2)*(1 + -1 + -1 -1) = t*(1+t) := by ring
  rw [hh] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w≠0 := hw
  unfold H
  field_simp
  <;> ring

end CDBipartite

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

theorem Coeff.face_ray_limit (p : Coeff)
    (hc : p.c=⟨0,0,0,0,0,0,0⟩) (hb : p.b=⟨0,0,0,0,0,0,0⟩)
    (he : p.e=⟨0,0,0,0,0,0,0⟩)
    (sx sy sz t L : ℝ) (hx : sx^2=1) (hy : sy^2=1)
    (hH : Tendsto (fun w=>H (signedSqrt sx 1 w) (signedSqrt sy t w)
      (signedSqrt sz (-1-t) w)/w^2) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun w=>p.val (signedSqrt sx 1 w) (signedSqrt sy t w)
      (signedSqrt sz (-1-t) w)/w^2) (𝓝[≠] 0) (𝓝 (p.aa+p.ab*t+p.bb*t^2+p.d*L)) := by
  have hA : Tendsto (fun _ : ℝ=>p.aa+p.ab*t+p.bb*t^2) (𝓝[≠] 0) (𝓝 (p.aa+p.ab*t+p.bb*t^2)) :=
    tendsto_const_nhds
  have hD : Tendsto (fun _ : ℝ=>p.d) (𝓝[≠] 0) (𝓝 p.d) := tendsto_const_nhds
  have hg := hA.add (hD.mul hH)
  apply hg.congr'
  have hp (k : ℝ) : ∀ᶠ w in 𝓝[≠] (0:ℝ), 0≤1+k*w := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).eventually
      (by simpa using le_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hp 1,hp t,self_mem_nhdsWithin] with w hX hY hw
  have hw' : w≠0 := hw
  have hq1 : q (signedSqrt sx 1 w)=w := by unfold q; rw [signedSqrt_sq hx hX]; ring
  have hq2 : q (signedSqrt sy t w)=t*w := by unfold q; rw [signedSqrt_sq hy hY]; ring
  simp [Coeff.val,hc,hb,he,Base.val,hq1,hq2]
  field_simp
  <;> ring

theorem Coeff.face_direction_nonnegative (p : Coeff) (hn : p.nonnegative) (hm : p.meanSeven=0)
    (t s : ℝ) (ht : 0≤s ∨ t*(1+t)≤ -t+s) :
    0≤p.aa+p.ab*t+p.bb*t^2+p.d*(-t+s) := by
  obtain ⟨hc,hb,he,hd⟩ := p.supporting_face hn hm
  have apply_ray (sx sy sz L : ℝ) (hx : sx^2=1) (hy : sy^2=1) (hz : sz^2=1)
      (hH : Tendsto (fun w=>H (signedSqrt sx 1 w) (signedSqrt sy t w)
      (signedSqrt sz (-1-t) w)/w^2) (𝓝[≠] 0) (𝓝 L)) :
      0≤p.aa+p.ab*t+p.bb*t^2+p.d*L := by
    have hF := p.face_ray_limit hc hb he sx sy sz t L hx hy hH
    apply ge_of_tendsto hF
    have hS : ∀ᶠ w in 𝓝[≠] (0:ℝ), SphereQuartic (signedSqrt sx 1 w)
        (signedSqrt sy t w) (signedSqrt sz (-1-t) w) :=
      (signedSqrt_sphere_near_zero sx sy sz 1 t hx hy hz).filter_mono nhdsWithin_le_nhds
    filter_upwards [hS] with w hw
    exact div_nonneg (hn _ _ _ hw) (sq_nonneg _)
  rcases ht with h|h
  · have hF := apply_ray (-1) (-1) 1 (-t) (by norm_num) (by norm_num) (by norm_num) (first_corner_tangent t)
    nlinarith [mul_nonneg hd h]
  · have hF := apply_ray 1 (-1) (-1) (t*(1+t)) (by norm_num) (by norm_num) (by norm_num) (second_corner_tangent t)
    linarith [mul_le_mul_of_nonneg_left h hd]

#print axioms Coeff.face_direction_nonnegative
end CDBipartite
