import CircumradiusPerronPatch

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 2500000 in
theorem physicalPerron_envelope_sub_of_member (D : Set E) (hO : IsOpen D)
    (μ b : ℝ) (hμ : 0<μ) (hb : 0<b)
    (hv : physicalPerronEnvelope D μ b∈physicalPerronFamily D μ b) :
    LargestHessianViscositySub D μ (physicalPerronEnvelope D μ b) := by
  classical
  let v := physicalPerronEnvelope D μ b
  apply (viscositySub_rayleigh_iff D μ v).mpr
  intro x hx φ hφ hT
  by_contra! hbad
  have hUnit : ∃ e : E,‖e‖=1 := by
    obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x:=(0:E)) (r:=1)).mpr (by norm_num)
    exact ⟨e,by simpa [mem_sphere,dist_eq_norm] using he⟩
  have hpos : b<v x := viscosity_super_constant_contact D μ b hμ hb v hv.2.2 x hx
    hUnit (.of_forall fun y=>(hv.2.1 y).1)
  let ψ := fun y=>φ y+‖y-x‖^4
  have hψx : ContDiffAt ℝ 2 ψ x := hφ.add (quartic_smooth x).contDiffAt
  have hψ0 : ψ x=v x := by simpa [ψ] using hT.1.symm
  have hH : largestHessianRayleighValue ψ x=largestHessianRayleighValue φ x := by
    simpa [ψ] using hessian_add_quartic_center φ x hφ 1
  have hp : largestHessianRayleighValue ψ x+μ*ψ x<0 := by rwa [hH,hψ0]
  have hRayEv : ∀ᶠ y in 𝓝 x,largestHessianRayleighValue ψ y+μ*ψ y<0 :=
    ((largest_hessian_continuous_at ψ x hψx).add (continuousAt_const.mul hψx.continuousAt)).eventually_lt
      continuousAt_const hp
  let m := (b+v x)/2
  have hm : b<m := by dsimp [m];linarith
  have hm0 : m<v x := by dsimp [m];linarith
  have hPosEv : ∀ᶠ y in 𝓝 x,m<ψ y := continuousAt_const.eventually_lt hψx.continuousAt (hψ0 ▸ hm0)
  have hSmoothEv := hφ.eventually (by norm_num)
  have hNear := (show ∀ᶠ y in 𝓝 x,y∈D from hO.mem_nhds hx).and
    (hT.2.and (hSmoothEv.and (hRayEv.and hPosEv)))
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min ((m-b)/2) ((r/2)^4/2)
  have hδ : 0<δ := lt_min (by linarith) (by positivity)
  have hδm : δ≤m-b := (min_le_left _ _).trans (by linarith)
  have hδr : δ≤(r/2)^4 := (min_le_right _ _).trans (by nlinarith [sq_nonneg ((r/2)^2)])
  let χ := fun y=>ψ y-δ
  have hSmooth (y : E) (hy : y∈ball x r) : ContDiffAt ℝ 2 ψ y :=
    ((hrsub hy).2.2.1).add (quartic_smooth x).contDiffAt
  have hChi (y : E) (hy : y∈ball x r) : ContDiffAt ℝ 2 χ y :=
    (hSmooth y hy).sub contDiffAt_const
  have hBound (y : E) (hy : y∈ball x r) : b≤χ y := by
    have hh := (hrsub hy).2.2.2.2
    dsimp [χ]
    linarith
  have hRay (y : E) (hy : y∈ball x r) :
      largestHessianRayleighValue χ y+μ*χ y≤0 := by
    have hHχ : largestHessianRayleighValue χ y=largestHessianRayleighValue ψ y := by
      simpa [χ,sub_eq_add_neg] using hessian_const_shift_eq ψ y (-δ) (hSmooth y hy)
    rw [hHχ]
    have hh := (hrsub hy).2.2.2.1
    dsimp [χ]
    nlinarith only [hh,mul_nonneg hμ.le hδ.le]
  have hCollar (y : E) (hy : y∈ball x r) (hyR : r/2<dist y x) : v y≤χ y := by
    have hh := (hrsub hy).2.1
    rw [dist_eq_norm] at hyR
    have h4 : (r/2)^4≤‖y-x‖^4 := pow_le_pow_left₀ (by positivity) hyR.le _
    dsimp [χ,ψ]
    linarith only [hh,h4,hδr]
  let w := physicalPerronPatch v χ x r
  have hw : w∈physicalPerronFamily D μ b :=
    physicalPerron_patch_member D μ b v χ hv x r hr
      (fun y hy=>(hrsub hy).1) hChi hBound hRay hCollar
  have hle := physicalPerron_le_member D μ b w hw x
  have hEq : w x=min (v x) (χ x) := by
    simp [w,physicalPerronPatch,mem_ball_self hr]
  have hχ0 : χ x=v x-δ := by dsimp [χ];rw [hψ0]
  rw [hEq,hχ0] at hle
  have : v x≤v x-δ := hle.trans (min_le_right _ _)
  linarith

#print axioms physicalPerron_envelope_sub_of_member
end
end Circumradius
