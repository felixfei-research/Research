import KleinGordonNonrealResolvent

open scoped ENNReal NNReal
open MeasureTheory intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev RayFunctions (a b : ℝ) := C(Set.Icc a b,Wiener)

noncomputable def clampInterval (a b : ℝ) (hab : a≤b) (t : ℝ) : Set.Icc a b :=
  ⟨max a (min b t),le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem clampInterval_continuous (a b : ℝ) (hab : a≤b) : Continuous (clampInterval a b hab) := by
  unfold clampInterval
  exact (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clampInterval_of_mem (a b : ℝ) (hab : a≤b) (t : ℝ) (ht : t∈Set.Icc a b) :
    clampInterval a b hab t=⟨t,ht⟩ := by
  apply Subtype.ext
  change max a (min b t)=t
  rw [min_eq_right ht.2,max_eq_right ht.1]

noncomputable def volterraRaw {a b : ℝ} (hab : a≤b)
    (K : C(Set.Icc a b × ℝ,Wiener →L[ℂ] Wiener)) (u : RayFunctions a b) : RayFunctions a b :=
  ⟨fun t=>∫ s : ℝ in a..t,K (t,s) (u (clampInterval a b hab s)),by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_subtype_val
    exact K.continuous.clm_apply (u.continuous.comp ((clampInterval_continuous a b hab).comp continuous_snd))⟩

theorem volterraRaw_apply {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (u : RayFunctions a b) (t : Set.Icc a b) : volterraRaw hab K u t = ∫ s : ℝ in a..t,K (t,s) (u (clampInterval a b hab s)) := rfl

theorem volterraIntegrand_continuous {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (u : RayFunctions a b) (t : Set.Icc a b) : Continuous (fun s : ℝ=>K (t,s) (u (clampInterval a b hab s))) := by
  exact (K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply (u.continuous.comp (clampInterval_continuous a b hab))

theorem volterraRaw_add {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (u v : RayFunctions a b) : volterraRaw hab K (u+v)=volterraRaw hab K u+volterraRaw hab K v := by
  apply ContinuousMap.ext
  intro t
  change (∫ s : ℝ in a..t,K (t,s) (u (clampInterval a b hab s)+v (clampInterval a b hab s)))=
    (∫ s : ℝ in a..t,K (t,s) (u (clampInterval a b hab s)))+(∫ s : ℝ in a..t,K (t,s) (v (clampInterval a b hab s)))
  simp only [map_add]
  exact intervalIntegral.integral_add ((volterraIntegrand_continuous hab K u t).intervalIntegrable _ _) ((volterraIntegrand_continuous hab K v t).intervalIntegrable _ _)

theorem volterraRaw_smul {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (z : ℂ) (u : RayFunctions a b) : volterraRaw hab K (z • u)=z • volterraRaw hab K u := by
  apply ContinuousMap.ext
  intro t
  change (∫ s : ℝ in a..t,K (t,s) (z • u (clampInterval a b hab s)))=z • (∫ s : ℝ in a..t,K (t,s) (u (clampInterval a b hab s)))
  simp only [map_smul]
  exact intervalIntegral.integral_smul z _

/-- The actual Volterra integral step is a bounded linear operator on a
complete space of continuous Wiener-valued functions. -/
theorem volterraRaw_norm_le {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (M : ℝ) (hM : 0≤M) (hK : ∀ t : Set.Icc a b,∀ s∈Set.Icc a b,‖K (t,s)‖≤M) (u : RayFunctions a b) :
    ‖volterraRaw hab K u‖≤(b-a)*M*‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hM) (norm_nonneg _))).mpr
  intro t
  rw [volterraRaw_apply]
  have ht : a≤(t:ℝ) := t.2.1
  have hbound (s : ℝ) (hs : s∈Set.uIoc a t) : ‖K (t,s) (u (clampInterval a b hab s))‖≤M*‖u‖ := by
    rw [Set.uIoc_of_le ht] at hs
    have hs' : s∈Set.Icc a b := ⟨hs.1.le,hs.2.trans t.2.2⟩
    refine ((K (t,s)).le_opNorm _).trans ?_
    exact mul_le_mul (hK t s hs') (ContinuousMap.norm_coe_le_norm u _) (norm_nonneg _) hM
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  have hh : (t:ℝ)-a≤b-a := by linarith [t.2.2]
  calc
    _ ≤ M*‖u‖*(b-a) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

noncomputable def volterraCLM {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (M : ℝ) (hM : 0≤M) (hK : ∀ t : Set.Icc a b,∀ s∈Set.Icc a b,‖K (t,s)‖≤M) : RayFunctions a b →L[ℂ] RayFunctions a b :=
  LinearMap.mkContinuous
    {toFun := volterraRaw hab K
     map_add' := volterraRaw_add hab K
     map_smul' := volterraRaw_smul hab K} ((b-a)*M) (volterraRaw_norm_le hab K M hM hK)

theorem volterraCLM_opNorm {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (M : ℝ) (hM : 0≤M) (hK : ∀ t : Set.Icc a b,∀ s∈Set.Icc a b,‖K (t,s)‖≤M) :
    ‖volterraCLM hab K M hM hK‖≤(b-a)*M := by
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sub_nonneg.mpr hab) hM) (volterraRaw_norm_le hab K M hM hK)

/-- Actual finite-step linear Volterra equation. Given the continuous known
forcing and kernel on the step and a strict norm bound, the solution exists
and is unique in the complete continuous Wiener-space function space. The
kernel may be the local continued-germ convolution/resolvent kernel; deriving
that split for the full nonlinear source is a distinct remaining theorem. -/
theorem volterra_step_exists_unique {a b : ℝ} (hab : a≤b) (K : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener))
    (M : ℝ) (hM : 0≤M) (hK : ∀ t : Set.Icc a b,∀ s∈Set.Icc a b,‖K (t,s)‖≤M)
    (hsmall : (b-a)*M<1) (B : RayFunctions a b) : ∃! u : RayFunctions a b,
    u=B+volterraRaw hab K u := by
  let L := volterraCLM hab K M hM hK
  have hL : ‖L‖<1 := (volterraCLM_opNorm hab K M hM hK).trans_lt hsmall
  let A := Units.oneSub L hL
  let u := (↑(A⁻¹) : RayFunctions a b →L[ℂ] RayFunctions a b) B
  have hA : (↑A : RayFunctions a b →L[ℂ] RayFunctions a b)=1-L := Units.val_oneSub L hL
  have hu : (↑A : RayFunctions a b →L[ℂ] RayFunctions a b) u=B := by
    dsimp [u]
    rw [←ContinuousLinearMap.mul_apply,Units.mul_inv,ContinuousLinearMap.one_apply]
  rw [hA,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at hu
  have hstep : u=B+volterraRaw hab K u := by
    change u=B+L u
    exact sub_eq_iff_eq_add.mp hu
  refine ⟨u,hstep,?_⟩
  intro v hv
  have hAv : (↑A : RayFunctions a b →L[ℂ] RayFunctions a b) v=B := by
    rw [hA,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    change v-L v=B
    exact sub_eq_iff_eq_add.mpr hv
  calc
    v = (↑(A⁻¹) : RayFunctions a b→L[ℂ] RayFunctions a b) ((↑A : RayFunctions a b→L[ℂ] RayFunctions a b) v) := by
      rw [←ContinuousLinearMap.mul_apply,Units.inv_mul,ContinuousLinearMap.one_apply]
    _ = u := by rw [hAv]

theorem wienerConvolutionCLM_opNorm (p : Wiener) : ‖wienerConvolutionCLM p‖≤‖p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact wienerConvolution_norm_le p

/-- The actual continuous Wiener kernel for the nonreal-ray local Volterra
step, using the exact diagonal resolvent rather than an abstract inverse. -/
noncomputable def rayVolterraKernel (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : p.im≠0)
    (K : C(ℝ,Wiener)) : C(Set.Icc a b × ℝ,Wiener→L[ℂ] Wiener) :=
  ⟨fun x=>(wienerConvolutionCLM (K ((x.1:ℝ)-x.2))).comp
      (rayInverseCLM p (clampInterval a b hab x.2) a ha (clampInterval a b hab x.2).2.1 hp),by
    apply Continuous.clm_comp
    · exact wienerConvolutionCLM.continuous.comp (K.continuous.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_snd))
    · exact (rayInverse_continuous p a b ha hab hp).comp ((clampInterval_continuous a b hab).comp continuous_snd)⟩

theorem rayVolterraKernel_apply (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : p.im≠0)
    (K : C(ℝ,Wiener)) (t : Set.Icc a b) (s : ℝ) (v : Wiener) :
    rayVolterraKernel p a b ha hab hp K (t,s) v =
      wienerConvolution (K ((t:ℝ)-s)) (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp v) := rfl

theorem rayVolterraKernel_bound (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : p.im≠0)
    (K : C(ℝ,Wiener)) (L : ℝ) (hL : 0≤L) (hK : ∀ w : ℝ,|w|≤b-a→‖K w‖≤L*|w|)
    (t : Set.Icc a b) (s : ℝ) (hs : s∈Set.Icc a b) :
    ‖rayVolterraKernel p a b ha hab hp K (t,s)‖≤L*(b-a)*rayBound p a := by
  have hts : |(t:ℝ)-s|≤b-a := by
    rw [abs_le]
    constructor <;> linarith [t.2.1,t.2.2,hs.1,hs.2]
  have hk := (hK _ hts).trans (mul_le_mul_of_nonneg_left hts hL)
  change ‖(wienerConvolutionCLM (K ((t:ℝ)-s))).comp _‖≤_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((wienerConvolutionCLM_opNorm _).trans hk) (rayInverseCLM_opNorm p _ a ha _ hp) (norm_nonneg _) (mul_nonneg hL (sub_nonneg.mpr hab))

/-- An actual local continuation step for the concrete nonreal-ray Wiener
Volterra integral with exact resolvent and a linear-vanishing known kernel.
The quadratic step-size gain is obtained from the true continuous Wiener
convolution and compact-ray resolvent. The caller must still establish that
the full nonlinear germ source admits this split and supplies the forcing B. -/
theorem actual_ray_volterra_step (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : p.im≠0)
    (K : C(ℝ,Wiener)) (L : ℝ) (hL : 0≤L) (hK : ∀ w : ℝ,|w|≤b-a→‖K w‖≤L*|w|)
    (hsmall : L*(b-a)^2*rayBound p a<1) (B : RayFunctions a b) : ∃! u : RayFunctions a b,
    ∀ t : Set.Icc a b, u t=B t+∫ s : ℝ in a..t,
      wienerConvolution (K ((t:ℝ)-s)) (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp (u (clampInterval a b hab s))) := by
  let M := L*(b-a)*rayBound p a
  have hM : 0≤M := mul_nonneg (mul_nonneg hL (sub_nonneg.mpr hab)) (by unfold rayBound;positivity)
  have hs : (b-a)*M<1 := by dsimp [M];linear_combination hsmall
  obtain ⟨u,hu,huniq⟩ := volterra_step_exists_unique hab (rayVolterraKernel p a b ha hab hp K) M hM (rayVolterraKernel_bound p a b ha hab hp K L hL hK) hs B
  refine ⟨u,?_,?_⟩
  · intro t
    have he := congrArg (fun v : RayFunctions a b=>v t) hu
    change u t=B t+volterraRaw hab (rayVolterraKernel p a b ha hab hp K) u t at he
    simpa only [volterraRaw_apply,rayVolterraKernel_apply] using he
  · intro v hv
    apply huniq v
    apply ContinuousMap.ext
    intro t
    change v t=B t+volterraRaw hab (rayVolterraKernel p a b ha hab hp K) v t
    simpa only [volterraRaw_apply,rayVolterraKernel_apply] using hv t

end KGActual

#print axioms KGActual.volterraRaw_norm_le
#print axioms KGActual.volterra_step_exists_unique

#print axioms KGActual.rayVolterraKernel_bound
#print axioms KGActual.actual_ray_volterra_step
