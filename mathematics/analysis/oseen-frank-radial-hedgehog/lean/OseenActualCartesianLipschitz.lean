import OseenActualLocalLipschitz
open Set Filter Real
noncomputable section
namespace OseenRecovery

theorem localLipContinuous {E F:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {f:E→F} {x:E}
    (h:LocalLipAt f x) : ContinuousAt f x := by
  obtain ⟨K,s,hs,hK⟩:=h
  exact hK.continuousOn.continuousAt hs

theorem localLipComp {E F G:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G] {f:E→F} {g:F→G} {x:E}
    (hf:LocalLipAt f x) (hg:LocalLipAt g (f x)) : LocalLipAt (g ∘ f) x := by
  obtain ⟨K,s,hs,hK⟩:=hf
  obtain ⟨L,t,ht,hL⟩:=hg
  have hc:=localLipContinuous (show LocalLipAt f x from ⟨K,s,hs,hK⟩)
  refine ⟨L*K,s∩f ⁻¹' t,inter_mem hs (hc.preimage_mem_nhds ht),?_⟩
  exact hL.comp (hK.mono inter_subset_left) (fun z hz=>hz.2)

theorem localLipProd {E F G:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G] {f:E→F} {g:E→G} {x:E}
    (hf:LocalLipAt f x) (hg:LocalLipAt g x) : LocalLipAt (fun y=>(f y,g y)) x := by
  obtain ⟨K,s,hs,hK⟩:=hf
  obtain ⟨L,t,ht,hL⟩:=hg
  exact ⟨max K L,s∩t,inter_mem hs ht,(hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)⟩

theorem arccosLocalLip (z:ℝ) (hz:|z|<1) : LocalLipAt Real.arccos z := by
  obtain ⟨h0,hπ⟩ := arccos_interior z hz
  have hs := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hc : ∀ᶠ w in nhds z,Real.cos (Real.arccos w)=w := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with w hw
    exact Real.cos_arccos hw.1.le hw.2.le
  exact (HasStrictDerivAt.of_local_left_inverse Real.continuous_arccos.continuousAt (Real.hasStrictDerivAt_cos _) (neg_ne_zero.mpr hs) hc).hasStrictFDerivAt.exists_lipschitzOnWith

theorem radiusContDiffAt (y:Vec3) (hy:0<radius y) : ContDiffAt ℝ 1 radius y := by
  have hq : ContDiffAt ℝ 1 (fun z:Vec3=>vdot z z) y := by unfold vdot; fun_prop
  have hq0:vdot y y≠0 := by intro h; simp [radius,h] at hy
  exact hq.sqrt hq0

theorem radialLocalLip (y:Vec3) (hy:0<radius y) : LocalLipAt radialCartesian y := by
  apply localLipAtContDiff
  apply contDiffAt_pi.mpr
  intro i
  unfold radialCartesian
  exact (by fun_prop : ContDiffAt ℝ 1 (fun z:Vec3=>z i) y).div (radiusContDiffAt y hy) hy.ne'

theorem cartThetaLocalLip (y:Vec3) (hy:0<radius y) (hc:cylinder y≠0) : LocalLipAt cartTheta y := by
  have hρ2 : (radius y)^2=vdot y y := Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])
  have hc2 : (cylinder y)^2=y 0^2+y 1^2 := Real.sq_sqrt (by positivity)
  have hz:|y 2/radius y|<1 := by
    rw [abs_div,abs_of_pos hy,div_lt_iff₀ hy,one_mul]
    have hh:(y 2)^2<(radius y)^2 := by unfold vdot at hρ2; nlinarith only [hρ2,hc2,sq_pos_of_ne_zero hc]
    simpa [abs_of_pos hy] using (sq_lt_sq.mp hh)
  have hcd:ContDiffAt ℝ 1 (fun z:Vec3=>z 2/radius z) y := (by fun_prop : ContDiffAt ℝ 1 (fun z:Vec3=>z 2) y).div (radiusContDiffAt y hy) hy.ne'
  exact localLipComp (localLipAtContDiff hcd) (arccosLocalLip _ hz)

-- The smooth reconstruction uses the actual schedule values and taper.
abbrev LipInput := Vec3 × ℝ × ℝ × ℝ × ℝ
def lipInput (T γ l0 l r r0:ℝ) (z:Vec3) : LipInput :=
  (z,cartTheta z,scheduleA T (cartTime z),scheduleB T γ (cartTime z),taper l0 l r r0 (cartTheta z))
def lipParams (N:ℝ) (z:LipInput) : Params := ⟨z.2.2.2.2,0,z.2.2.1,0,z.2.2.2.1,0,N*(z.2.1-Real.pi/2),0⟩
def lipReconstruction (N:ℝ) (z:LipInput) : Vec3 :=
  let p:=lipParams N z
  fun i=>A p N⁻¹*radialCartesian z.1 i+B p N⁻¹*polarCartesian z.1 i+C p N⁻¹*azimuthCartesian z.1 i

theorem lipReconstruction_eq (T γ l0 l r r0 N:ℝ) (y:Vec3) (hc:cylinder y≠0) :
    lipReconstruction N (lipInput T γ l0 l r r0 y)=cartField T γ l0 l r r0 N y := by
  unfold lipReconstruction lipParams lipInput cartField
  simp [hc,physicalParams,polarParams,A,B,C,R,α,D]

theorem cartFieldLocalLip (T γ l0 l r r0 N:ℝ) (y:Vec3)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N)
    (hρ:0<radius y) (ht:0<cartTime y) : LocalLipAt (cartField T γ l0 l r r0 N) y := by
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
      obtain ⟨_,_,_,_,hb1⟩:=schedule_uniform T γ hT.le hγ (cartTime y) ht
      obtain ⟨h0,h1'⟩:=taperBounds l0 l r r0 h1 h2 h3 (cartTheta y)
      have hN0:0<N:=by linarith
      have he:|N⁻¹|≤1/2 := by rw [abs_of_pos (inv_pos.mpr hN0)]; simpa [one_div] using (inv_le_inv₀ hN0 (by norm_num : 0<(2:ℝ))).2 hN
      have hp:|taper l0 l r r0 (cartTheta y)|^2≤1 := by rw [abs_of_nonneg h0]; nlinarith
      unfold B D lipParams z lipInput
      simp only [abs_mul,abs_pow]
      calc
        _ ≤ (1/2:ℝ)*(1*(5/8)*1) := by gcongr; exact Real.abs_sin_le_one _
        _ < _ := by norm_num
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

#print axioms cartFieldLocalLip
end OseenRecovery
