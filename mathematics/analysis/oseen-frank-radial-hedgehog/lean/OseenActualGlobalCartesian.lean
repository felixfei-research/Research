import OseenActualSphereNull
open Set Filter Real MeasureTheory
noncomputable section
namespace OseenRecovery

theorem cartFieldExteriorLocalLip (T γ l0 l r r0 N:ℝ) (y:Vec3)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N)
    (hρ:0<radius y) (ht:cartTime y≤0) : LocalLipAt (cartField T γ l0 l r r0 N) y := by
  by_cases hc:cylinder y=0
  · have hθ : ContinuousAt cartTheta y := by
      unfold cartTheta
      exact Real.continuous_arccos.continuousAt.comp ((continuous_apply 2).continuousAt.div radius_continuous.continuousAt hρ.ne')
    obtain h0|hπ:=axisTheta y hρ hc
    · have hh : ∀ᶠ z in nhds y,cartTheta z<l0 := by apply hθ.eventually (Iio_mem_nhds _); rwa [h0]
      apply localLipCongr (radialLocalLip y hρ)
      filter_upwards [hh] with z hz
      exact cartFieldRadial T γ l0 l r r0 N z (by simp [taper,hz.le])
    · have hh : ∀ᶠ z in nhds y,r0<cartTheta z := by apply hθ.eventually (Ioi_mem_nhds _); rwa [hπ]
      apply localLipCongr (radialLocalLip y hρ)
      filter_upwards [hh] with z hz
      exact cartFieldRadial T γ l0 l r r0 N z (taperOutside l0 l r r0 _ h1 h2 h3 (Or.inr hz.le))
  · have hθ:=cartThetaLocalLip y hρ hc
    have htime:LocalLipAt cartTime y:=localLipAtContDiff ((radiusContDiffAt y hρ).log hρ.ne').neg
    have ha:=localLipComp htime (scheduleA_localLip T hT (cartTime y))
    have hb:=localLipComp htime (scheduleB_localLip T γ hT hγ (cartTime y))
    have hh:=localLipComp hθ (taper_localLip l0 l r r0 h1 h2 h3 (cartTheta y))
    have hinput : LocalLipAt (lipInput T γ l0 l r r0) y :=
      localLipProd (localLipAtContDiff contDiffAt_id) (localLipProd hθ (localLipProd ha (localLipProd hb hh)))
    let z:=lipInput T γ l0 l r r0 y
    have hB:|B (lipParams N z) N⁻¹|<1 := by
      simp [B,D,lipParams,z,lipInput,scheduleB,ht]
    have hrad:ContDiffAt ℝ 1 (fun q:LipInput=>radius q.1) z := by
      change ContDiffAt ℝ 1 (radius ∘ (fun q:LipInput=>q.1)) z
      exact (radiusContDiffAt y hρ).comp z (by fun_prop)
    have hcyl0 : y 0^2+y 1^2≠0 := by intro he; apply hc; simp [cylinder,he]
    have hcyl:ContDiffAt ℝ 1 (fun q:LipInput=>cylinder q.1) z := by
      unfold cylinder
      apply ContDiffAt.sqrt (by fun_prop)
      exact hcyl0
    have hα:ContDiffAt ℝ 1 (fun q:LipInput=>α (lipParams N q)) z := by unfold α lipParams; fun_prop
    have hβ:ContDiffAt ℝ 1 (fun q:LipInput=>B (lipParams N q) N⁻¹) z := by unfold B D lipParams; fun_prop
    have hR:ContDiffAt ℝ 1 (fun q:LipInput=>R (lipParams N q) N⁻¹) z := by
      unfold R radialAmp
      apply ContDiffAt.sqrt (contDiffAt_const.sub (hβ.pow 2))
      have hsq: (B (lipParams N z) N⁻¹)^2<1 := by nlinarith only [abs_lt.mp hB, sq_nonneg (B (lipParams N z) N⁻¹)]
      linarith
    have hA := hR.mul (Real.contDiff_cos.contDiffAt.comp z hα)
    have hC := hR.mul (Real.contDiff_sin.contDiffAt.comp z hα)
    have hrec:ContDiffAt ℝ 1 (lipReconstruction N) z := by
      apply contDiffAt_pi.mpr
      intro i
      have hrad' : ContDiffAt ℝ 1 (fun q:LipInput=>radialCartesian q.1 i) z :=
        (by fun_prop : ContDiffAt ℝ 1 (fun q:LipInput=>q.1 i) z).div hrad hρ.ne'
      have hp:ContDiffAt ℝ 1 (fun q:LipInput=>polarCartesian q.1 i) z := by
        fin_cases i <;> simp [polarCartesian]
        · exact (by fun_prop : ContDiffAt ℝ 1 (fun q:LipInput=>q.1 2*q.1 0) z).div (hrad.mul hcyl) (mul_ne_zero hρ.ne' hc)
        · exact (by fun_prop : ContDiffAt ℝ 1 (fun q:LipInput=>q.1 2*q.1 1) z).div (hrad.mul hcyl) (mul_ne_zero hρ.ne' hc)
        · exact hcyl.neg.div hrad hρ.ne'
      have hc':ContDiffAt ℝ 1 (fun q:LipInput=>azimuthCartesian q.1 i) z := by
        fin_cases i <;> simp [azimuthCartesian]
        · exact (by fun_prop : ContDiffAt ℝ 1 (fun q:LipInput=>-q.1 1) z).div hcyl hc
        · exact (by fun_prop : ContDiffAt ℝ 1 (fun q:LipInput=>q.1 0) z).div hcyl hc
        · fun_prop
      exact ((hA.mul hrad').add (hβ.mul hp)).add (hC.mul hc')
    apply localLipCongr (localLipComp hinput (localLipAtContDiff hrec))
    filter_upwards [cylinder_continuous.continuousAt.eventually_ne hc] with w hw
    exact (lipReconstruction_eq T γ l0 l r r0 N w hw).symm


theorem cartFieldAllLocalLip (T γ l0 l r r0 N:ℝ) (y:Vec3)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N)
    (hy:y≠0) : LocalLipAt (cartField T γ l0 l r r0 N) y := by
  rcases lt_or_ge 0 (cartTime y) with ht|ht
  · exact cartFieldLocalLip T γ l0 l r r0 N y hT hγ hp0 h1 h2 h3 hp1 hN (ballRadiusPositive y hy) ht
  · exact cartFieldExteriorLocalLip T γ l0 l r r0 N y hT hγ hp0 h1 h2 h3 hp1 hN (ballRadiusPositive y hy) ht

theorem cartFieldGlobalDiffAE (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y:Vec3,DifferentiableAt ℝ (cartField T γ l0 l r r0 N) y := by
  have hi:∀ᵐ y:Vec3,y∈euclideanUnitBall→DifferentiableAt ℝ (cartField T γ l0 l r r0 N) y :=
    (ae_restrict_iff' ballMeasurable).mp (actualFieldDifferentiableAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
  filter_upwards [hi,aeRadiusNotOne] with y hy hr
  by_cases hin:y∈euclideanUnitBall
  · exact hy hin
  · have hrad:1<radius y := by
      change ¬vdot y y<1 at hin
      have hh:=radiusSq y
      have h0:0≤radius y:=Real.sqrt_nonneg _
      exact lt_of_le_of_ne (by nlinarith only [le_of_not_gt hin,hh,h0]) (Ne.symm hr)
    have he:cartField T γ l0 l r r0 N =ᶠ[nhds y] radialCartesian := by
      filter_upwards [radius_continuous.continuousAt.eventually (Ioi_mem_nhds hrad)] with z hz
      exact cartExteriorRadial T γ l0 l r r0 N z hz.le
    exact (radialCartesian_diff y (by linarith)).congr_of_eventuallyEq he

theorem cartFieldGlobalUnitAE (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y:Vec3,vdot (cartField T γ l0 l r r0 N y) (cartField T γ l0 l r r0 N y)=1 := by
  have hi:∀ᵐ y:Vec3,y∈euclideanUnitBall→vdot (cartField T γ l0 l r r0 N y) (cartField T γ l0 l r r0 N y)=1 :=
    (ae_restrict_iff' ballMeasurable).mp (actualFieldUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)
  filter_upwards [hi] with y hy
  by_cases hin:y∈euclideanUnitBall
  · exact hy hin
  · have hrad:1≤radius y := by
      change ¬vdot y y<1 at hin
      have hh:=radiusSq y
      have h0:0≤radius y:=Real.sqrt_nonneg _
      nlinarith only [le_of_not_gt hin,hh,h0]
    rw [cartExteriorRadial T γ l0 l r r0 N y hrad]
    exact radialUnit y (by linarith)

#print axioms cartFieldAllLocalLip
#print axioms cartFieldGlobalDiffAE
#print axioms cartFieldGlobalUnitAE
end OseenRecovery
