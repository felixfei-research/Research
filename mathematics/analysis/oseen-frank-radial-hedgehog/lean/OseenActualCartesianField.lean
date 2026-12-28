import OseenActualChartFullMeasure
open Real Set Filter
noncomputable section
namespace OseenRecovery

def radius (y:Vec3) := Real.sqrt (vdot y y)
def cylinder (y:Vec3) := Real.sqrt (y 0^2+y 1^2)
def cartTime (y:Vec3) := -Real.log (radius y)
def cartTheta (y:Vec3) := Real.arccos (y 2/radius y)
def radialCartesian (y:Vec3) : Vec3 := fun i=>y i/radius y
def polarCartesian (y:Vec3) : Vec3 :=
  ![y 2*y 0/(radius y*cylinder y),y 2*y 1/(radius y*cylinder y),-cylinder y/radius y]
def azimuthCartesian (y:Vec3) : Vec3 := ![-y 1/cylinder y,y 0/cylinder y,0]

def cartField (T γ l0 l r r0 N:ℝ) (y:Vec3) : Vec3 :=
  if cylinder y=0 then radialCartesian y else
    let p:=physicalParams T γ l0 l r r0 N (cartTime y) (cartTheta y)
    fun i=>A p N⁻¹*radialCartesian y i+B p N⁻¹*polarCartesian y i+C p N⁻¹*azimuthCartesian y i

theorem radiusChart (x:Vec3) : radius (chartMap x)=Real.exp (-(x 0)) := by
  unfold radius; rw [chartMapRadius,Real.sqrt_sq (Real.exp_pos _).le]

theorem cylinderChart (x:Vec3) (hx:x∈chartDomain) :
    cylinder (chartMap x)=Real.exp (-(x 0))*Real.sin (x 1) := by
  have hsin : 0<Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1
  have he : (chartMap x 0)^2+(chartMap x 1)^2=(Real.exp (-(x 0))*Real.sin (x 1))^2 := by
    simp [chartMap,chart,eR]
    calc
      _ = (Real.exp (-(x 0))*Real.sin (x 1))^2*(Real.sin (x 2)^2+Real.cos (x 2)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  unfold cylinder; rw [he,Real.sqrt_sq (mul_pos (Real.exp_pos _) hsin).le]

theorem cartTimeChart (x:Vec3) : cartTime (chartMap x)=x 0 := by
  unfold cartTime; rw [radiusChart,Real.log_exp,neg_neg]

theorem cartThetaChart (x:Vec3) (hx:x∈chartDomain) :
    cartTheta (chartMap x)=x 1 := by
  unfold cartTheta
  rw [radiusChart]
  have h : chartMap x 2 / Real.exp (-(x 0))=Real.cos (x 1) := by
    simp [chartMap,chart,eR]
    all_goals try field_simp [(Real.exp_pos (-(x 0))).ne']
  rw [h,Real.arccos_cos hx.2.1.le hx.2.2.1.le]

theorem cartFramesChart (x:Vec3) (hx:x∈chartDomain) :
    radialCartesian (chartMap x)=eR (x 1) (x 2) ∧
    polarCartesian (chartMap x)=eθ (x 1) (x 2) ∧
    azimuthCartesian (chartMap x)=eφ (x 2) := by
  have he : Real.exp (-(x 0))≠0 := (Real.exp_pos _).ne'
  have hs : Real.sin (x 1)≠0 := (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1).ne'
  constructor
  · funext i; unfold radialCartesian; rw [radiusChart]; unfold chartMap chart; field_simp [he]
  constructor
  · funext i; unfold polarCartesian; rw [radiusChart,cylinderChart x hx]; fin_cases i <;> simp [chartMap,chart,eR,eθ] <;> field_simp [he,hs] <;> ring
  · funext i; unfold azimuthCartesian; rw [cylinderChart x hx]; fin_cases i <;> simp [chartMap,chart,eR,eφ] <;> field_simp [he,hs] <;> ring

theorem cartFieldChart (T γ l0 l r r0 N:ℝ) (x:Vec3) (hx:x∈chartDomain) :
    cartField T γ l0 l r r0 N (chartMap x) =
      physicalField T γ l0 l r r0 N (x 0) (x 1) (x 2) := by
  have hc : cylinder (chartMap x)≠0 := by rw [cylinderChart x hx]; exact mul_ne_zero (Real.exp_pos _).ne' (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1).ne'
  obtain ⟨hr,ht,hp⟩ := cartFramesChart x hx
  unfold cartField physicalField
  simp only [hc,if_false,cartTimeChart,cartThetaChart x hx,hr,ht,hp]
  rfl

theorem cartFieldTrace (T γ l0 l r r0 N:ℝ) (y:Vec3) (hy:radius y=1) :
    cartField T γ l0 l r r0 N y = y := by
  have ht:cartTime y=0 := by simp [cartTime,hy]
  unfold cartField
  split
  · funext i; simp [radialCartesian,hy]
  · rw [ht]
    funext i
    simp [physicalParams,polarParams,A,B,C,α,D,radialComp,azimuthComp,radialAmp,scheduleA,scheduleB,radialCartesian,hy]

theorem cartFieldRadial (T γ l0 l r r0 N:ℝ) (y:Vec3)
    (h:taper l0 l r r0 (cartTheta y)=0) :
    cartField T γ l0 l r r0 N y=radialCartesian y := by
  unfold cartField
  split
  · rfl
  · funext i; simp [physicalParams,polarParams,A,B,C,α,D,radialComp,azimuthComp,radialAmp,h]

theorem radius_continuous : Continuous radius := by unfold radius vdot; fun_prop
theorem cylinder_continuous : Continuous cylinder := by unfold cylinder; fun_prop

theorem axisTheta (y:Vec3) (hρ:0<radius y) (hc:cylinder y=0) :
    cartTheta y=0 ∨ cartTheta y=Real.pi := by
  have hρ2 : (radius y)^2=vdot y y := Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  have hc2 : (cylinder y)^2=y 0^2+y 1^2 := Real.sq_sqrt (by positivity)
  rw [hc] at hc2
  unfold vdot at hρ2
  have h : (y 2)^2=(radius y)^2 := by linarith only [hρ2,hc2]
  have he : y 2/radius y=1 ∨ y 2/radius y= -1 := by
    have hsq : (y 2/radius y)^2=1 := by field_simp [hρ.ne']; nlinarith only [h]
    exact (sq_eq_one_iff.mp hsq)
  rcases he with hy|hy
  · left; simp [cartTheta,hy]
  · right; simp [cartTheta,hy]

theorem cartFieldContinuousAt (T γ l0 l r r0 N:ℝ) (y:Vec3)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi)
    (hρ:0<radius y) :
    ContinuousAt (cartField T γ l0 l r r0 N) y := by
  have ht : ContinuousAt cartTime y := by
    unfold cartTime
    exact ((Real.continuousAt_log hρ.ne').comp radius_continuous.continuousAt).neg
  have hθ : ContinuousAt cartTheta y := by
    unfold cartTheta
    exact Real.continuous_arccos.continuousAt.comp ((continuous_apply 2).continuousAt.div radius_continuous.continuousAt hρ.ne')
  have hr : ContinuousAt radialCartesian y := by
    unfold radialCartesian
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply i).continuousAt.div radius_continuous.continuousAt hρ.ne'
  by_cases hc:cylinder y=0
  · obtain h0|hπ := axisTheta y hρ hc
    · have hh : ∀ᶠ z in nhds y,cartTheta z<l0 := by
        apply hθ.eventually (Iio_mem_nhds _); rwa [h0]
      apply hr.congr
      filter_upwards [hh] with z hz
      exact (cartFieldRadial T γ l0 l r r0 N z (by simp [taper,hz.le])).symm
    · have hh : ∀ᶠ z in nhds y,r0<cartTheta z := by
        apply hθ.eventually (Ioi_mem_nhds _); rwa [hπ]
      apply hr.congr
      filter_upwards [hh] with z hz
      have htz : taper l0 l r r0 (cartTheta z)=0 := by
        simp [taper,not_le.mpr (h1.trans (h2.trans (h3.trans hz))),not_lt.mpr (h2.trans (h3.trans hz)).le,
          not_le.mpr (h3.trans hz),not_lt.mpr hz.le]
      exact (cartFieldRadial T γ l0 l r r0 N z htz).symm
  · let F := fun z:Vec3=>
      let p:=physicalParams T γ l0 l r r0 N (cartTime z) (cartTheta z)
      fun i=>A p N⁻¹*radialCartesian z i+B p N⁻¹*polarCartesian z i+C p N⁻¹*azimuthCartesian z i
    have hC : ContinuousAt F y := by
      have hsa := (scheduleA_continuous T hT).continuousAt.comp ht
      have hsb := (scheduleB_continuous T γ hT hγ).continuousAt.comp ht
      have hht := (taper_continuous l0 l r r0 h1 h2 h3).continuousAt.comp hθ
      have hcy := cylinder_continuous.continuousAt (x:=y)
      have hrad := radius_continuous.continuousAt (x:=y)
      let p := fun z:Vec3=>physicalParams T γ l0 l r r0 N (cartTime z) (cartTheta z)
      have hξ : ContinuousAt (fun z=>N*(cartTheta z-Real.pi/2)) y := continuousAt_const.mul (hθ.sub continuousAt_const)
      have hcosξ := Real.continuous_cos.continuousAt.comp hξ
      have hsin2ξ := Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hξ : ContinuousAt (fun z=>2*(N*(cartTheta z-Real.pi/2))) y)
      have hα : ContinuousAt (fun z=>α (p z)) y := (hht.mul hsa).mul hcosξ
      have hB : ContinuousAt (fun z=>B (p z) N⁻¹) y := continuousAt_const.mul (((hht.pow 2).mul hsb).mul hsin2ξ)
      have hR : ContinuousAt (fun z=>R (p z) N⁻¹) y := Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hB.pow 2))
      have hA : ContinuousAt (fun z=>A (p z) N⁻¹) y := hR.mul (Real.continuous_cos.continuousAt.comp hα)
      have hCv : ContinuousAt (fun z=>C (p z) N⁻¹) y := hR.mul (Real.continuous_sin.continuousAt.comp hα)
      have hpcomp (i:Fin 3) : ContinuousAt (fun z=>polarCartesian z i) y := by
        fin_cases i <;> simp [polarCartesian]
        · exact (((continuous_apply 2).continuousAt.mul (continuous_apply 0).continuousAt).div (hrad.mul hcy) (mul_ne_zero hρ.ne' hc))
        · exact (((continuous_apply 2).continuousAt.mul (continuous_apply 1).continuousAt).div (hrad.mul hcy) (mul_ne_zero hρ.ne' hc))
        · exact hcy.neg.div hrad hρ.ne'
      have hacomp (i:Fin 3) : ContinuousAt (fun z=>azimuthCartesian z i) y := by
        fin_cases i <;> simp [azimuthCartesian]
        · exact (continuous_apply 1).continuousAt.neg.div hcy hc
        · exact (continuous_apply 0).continuousAt.div hcy hc
        · exact continuousAt_const
      apply continuousAt_pi.mpr
      intro i
      exact ((hA.mul ((continuous_apply i).continuousAt.comp hr)).add (hB.mul (hpcomp i))).add (hCv.mul (hacomp i))

    apply hC.congr
    have hne : ∀ᶠ z in nhds y,cylinder z≠0 := cylinder_continuous.continuousAt.eventually_ne hc
    filter_upwards [hne] with z hz
    simp [cartField,hz,F]

#print axioms cartFieldChart
#print axioms cartFieldTrace
#print axioms cartFieldContinuousAt
end OseenRecovery
