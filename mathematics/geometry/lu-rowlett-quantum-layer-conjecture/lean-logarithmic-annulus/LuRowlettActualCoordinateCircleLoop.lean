import LuRowlettActualPolarCircleLength
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem originalCircleAngleMap (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
    2*Real.pi*t-Real.pi∈Icc (-Real.pi) Real.pi:=by
  exact ⟨by nlinarith [mul_nonneg Real.pi_pos.le ht.1],by nlinarith [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]⟩

theorem originalCirclePointEndpoints (r ρ:ℝ):originalCirclePoint r ρ 0=originalCirclePoint r ρ 1:=by
  have h0:=originalCirclePointWinding r ρ 0
  have h1:=originalCirclePointWinding r ρ 1
  have hC0:unitWindingCircle 0=1:=by simp [unitWindingCircle]
  have hC1:unitWindingCircle 1=1:=by
    unfold unitWindingCircle
    simp only [mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [show (2:ℂ)*(Real.pi:ℂ)*Complex.I=((2:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I) by ring,Complex.exp_nat_mul]
    simp [Complex.exp_pi_mul_I]
  rw [hC0] at h0
  rw [hC1] at h1
  have he:=h0.trans h1.symm
  exact neg_injective he

/-- From an original conformal coordinate chart, the actual angular path is
reparameterized at constant intrinsic speed. Its total length is the exact
normalized annular physical-circle quantity used in scale escape. -/
theorem actualCoordinateCircleLoop {P E:Type*} [MetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (emb:P→E) (hlen:IntrinsicLengthControlled emb) (chart:OpenPartialHomeomorph P ℂ)
    (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ) (γ r ρ:ℝ) (hr:0<r) (hρ:0<ρ)
    (hChart:∀ θ∈Icc (-Real.pi) Real.pi,r • polarPoint ρ θ∈chart.target)
    (hAd:∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z)
    (hAc:ContinuousOn (fderiv ℝ (emb ∘ chart.symm)) chart.target)
    (hConf:∀ θ∈Icc (-Real.pi) Real.pi,∀ u,‖fderiv ℝ (emb ∘ chart.symm) (r • polarPoint ρ θ) u‖=
        Real.exp (v (r • polarPoint ρ θ))*‖u‖)
    (hv:∀ θ∈Ioo (-Real.pi) Real.pi,v (r • polarPoint ρ θ)=
      conformalLogFactor μ h γ ((r:ℂ)*polarPoint ρ θ)-f ((r:ℂ)*polarPoint ρ θ))
    (L:ℝ) (hL:0≤L) (hLen:physicalCircleLength μ h f γ r ρ≤ENNReal.ofReal L):
    let b:=chart.symm (originalCirclePoint r ρ 0)
    ∃ (loop:ℝ→P) (param:ℝ→ℝ),
      Continuous loop ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) 1,dist (loop t) (loop u)≤L*|t-u|) ∧
      loop 0=b ∧ loop 1=b ∧
      ContinuousOn param (Icc 0 1) ∧ MapsTo param (Icc 0 1) (Icc 0 1) ∧
      param 0=0 ∧ param 1=1 ∧
      (∀ t∈Icc (0:ℝ) 1,-chart (loop (param t))=(r*ρ:ℝ)*unitWindingCircle t):=by
  dsimp only
  let A:=emb ∘ chart.symm
  let old:=fun t=>chart.symm (originalCirclePoint r ρ t)
  let b:=old 0
  let D:=fun t=> (2*Real.pi) • fderiv ℝ A (originalCirclePoint r ρ t)
    (r • ((ρ:ℂ)*angularUnit (2*Real.pi*t-Real.pi)))
  have hPoint:Continuous (originalCirclePoint r ρ):=by
    unfold originalCirclePoint polarPoint
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hMap:MapsTo (originalCirclePoint r ρ) (Icc 0 1) chart.target:=fun t ht=>hChart _ (originalCircleAngleMap t ht)
  have hOld:ContinuousOn old (Icc 0 1):=chart.continuousOn_symm.comp hPoint.continuousOn hMap
  have hOld1:old 1=b:=by unfold old b;rw [←originalCirclePointEndpoints r ρ]
  have hD:∀ t∈Icc (0:ℝ) 1,HasDerivAt (emb ∘ old) (D t) t:=by
    intro t ht
    have hD':=(hAd _ (hMap ht)).hasFDerivAt.comp_hasDerivAt t (originalCirclePointDeriv r ρ t)
    simpa only [D,old,A,Function.comp_apply,map_smul] using hD'
  have hDc:ContinuousOn D (Icc 0 1):=by
    apply ContinuousOn.const_smul
    exact (hAc.comp hPoint.continuousOn hMap).clm_apply (by unfold angularUnit;fun_prop)
  have hDp:∀ t∈Icc (0:ℝ) 1,0<‖D t‖:=by
    intro t ht
    unfold D originalCirclePoint
    unfold A
    rw [norm_smul,hConf _ (originalCircleAngleMap t ht),norm_smul]
    simp only [norm_mul,Complex.norm_real,angularUnitNorm,mul_one,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hρ,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num:0<(2:ℝ))]
    positivity
  obtain ⟨loop,param,hlc,hlip,hl0,hl1,hpc,hpU,hp0,hp1,hloop⟩:=actualArcLengthLoop emb hlen old b hOld rfl hOld1 D hD hDc hDp
  have hDcθ:ContinuousOn (physicalAngularSpeed A r ρ) (Icc (-Real.pi) Real.pi):=by
    have hP:Continuous (fun θ=>r • polarPoint ρ θ):=by unfold polarPoint; simp only [Complex.polarCoord_symm_apply];fun_prop
    exact ((hAc.comp hP.continuousOn hChart).clm_apply (by unfold angularUnit;fun_prop)).norm
  have hθMetric:∀ θ∈Ioo (-Real.pi) Real.pi,physicalAngularSpeed A r ρ θ=
    scaleFactor μ h γ r*(ρ*Real.sqrt (unsmoothedNormalizedMetric μ h f γ r (polarPoint ρ θ))):=by
    intro θ ht
    have hs:0<scaleFactor μ h γ r:=by unfold scaleFactor;positivity
    apply physicalAngularSpeedMetric A r ρ _ hr hρ hs _ v θ _ (hConf θ ⟨ht.1.le,ht.2.le⟩)
    unfold unsmoothedNormalizedMetric originalNormalizedMetric
    rw [hv θ ht,show 2*(conformalLogFactor μ h γ ((r:ℂ)*polarPoint ρ θ)-f ((r:ℂ)*polarPoint ρ θ))=
        2*conformalLogFactor μ h γ ((r:ℂ)*polarPoint ρ θ)+(-2*f ((r:ℂ)*polarPoint ρ θ)) by ring,Real.exp_add]
    ring
  have hSpeed: (fun t=>‖D t‖)=(fun t=>2*Real.pi*physicalAngularSpeed A r ρ (2*Real.pi*t-Real.pi)):=by
    funext t
    unfold D physicalAngularSpeed originalCirclePoint
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*Real.pi)]
  have hTotal:ENNReal.ofReal (arcLength (fun t=>‖D t‖) 1)=physicalCircleLength μ h f γ r ρ:=by
    rw [hSpeed,normalizedCircleArcLength]
    exact chartPhysicalCircleLengthExact A μ h f γ r ρ hr hρ hDcθ hθMetric
  have hLen':arcLength (fun t=>‖D t‖) 1≤L:= (ENNReal.ofReal_le_ofReal_iff hL).1 (hTotal ▸ hLen)
  let clamp:=fun t:ℝ=>max 0 (min 1 t)
  have hcl:∀ t,clamp t∈Icc 0 1:=fun t=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hclc:Continuous clamp:=continuous_const.max (continuous_const.min continuous_id)
  have hclEq:∀ t∈Icc (0:ℝ) 1,clamp t=t:=fun t ht=>by unfold clamp;rw [min_eq_right ht.2,max_eq_right ht.1]
  let loop':=loop ∘ clamp
  have hloop'c:Continuous loop':=hlc.comp_continuous hclc hcl
  refine ⟨loop',param,hloop'c,?_,?_,?_,hpc,hpU,hp0,hp1,?_⟩
  · intro t ht u hu
    change dist (loop (clamp t)) (loop (clamp u))≤_
    rw [hclEq t ht,hclEq u hu]
    exact (hlip t ht u hu).trans (mul_le_mul_of_nonneg_right hLen' (abs_nonneg _))
  · change loop (clamp 0)=b;rw [hclEq 0 (by norm_num),hl0]
  · change loop (clamp 1)=b;rw [hclEq 1 (by norm_num),hl1]
  · intro t ht
    change -chart (loop (clamp (param t)))=_
    rw [hclEq _ (hpU ht),hloop t ht]
    change -chart (chart.symm (originalCirclePoint r ρ t))=_
    rw [chart.right_inv (hMap ht)]
    exact originalCirclePointWinding r ρ t

#print axioms actualCoordinateCircleLoop
end
end LuRowlettLogPotential
