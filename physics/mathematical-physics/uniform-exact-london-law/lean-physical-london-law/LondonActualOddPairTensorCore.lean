import LondonActualOddAtomicCoreDensity
import LondonActualOddDirichletExhaustion
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonAtomicComponent (v:E):Lp E 2 μ→L[ℝ] Lp ℝ 2 μ:=(innerSL ℝ v).compLpL 2 μ

lemma london_atomic_component_ae (v:E)(u:Lp E 2 μ):∀ᵐx:E ∂μ,londonAtomicComponent μ v u x=⟪v,u x⟫_ℝ:=
  (innerSL ℝ v).coeFn_compLp u

def londonPairTensorGraph (b:OrthonormalBasis I ℝ E)(u v:LondonAtomicH1Graph μ):LondonPhysicalH1Graph μ I:=
    (londonL2Tensor μ u.1 v.1,
      (fun j:I=>londonL2Tensor μ (londonAtomicComponent μ (b j) u.2) v.1),
      fun j:I=>londonL2Tensor μ u.1 (londonAtomicComponent μ (b j) v.2))

def londonCompactAtomicTensor (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)
    (r s:ℝ)(hr:0≤r)(hSuppF:∀x:E,r≤‖x‖→f x=0)(hSuppG:∀x:E,s≤‖x‖→g x=0)
    (hOddF:∀x:E,f (-x)= -f x)(hOddG:∀x:E,g (-x)= -g x):LondonCompactOddPair E where
  wave:=fun x y=>f x*g y
  smooth:=(hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  oddLeft:=fun x y=>by rw [hOddF,neg_mul]
  oddRight:=fun x y=>by rw [hOddG,mul_neg]
  radius:=max r s
  radius_nonneg:=hr.trans (le_max_left _ _)
  suppL:=fun x y hx=>by rw [hSuppF x ((le_max_left _ _).trans hx),zero_mul]
  suppR:=fun x y hy=>by rw [hSuppG y ((le_max_right _ _).trans hy),mul_zero]

lemma london_fderiv_tensor (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(p q:E×E):
    fderiv ℝ (fun p:E×E=>f p.1*g p.2) p q=
      ⟪londonAtomicGradient f p.1,q.1⟫_ℝ*g p.2+f p.1*⟪londonAtomicGradient g p.2,q.2⟫_ℝ:=by
  have hF:=((london_atomic_gradient_actual f hf).2 p.1).comp p (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hG:=((london_atomic_gradient_actual g hg).2 p.2).comp p (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have H:=hF.mul hG
  change HasFDerivAt (fun p:E×E=>f p.1*g p.2)
    (f p.1•((innerSL ℝ (londonAtomicGradient g p.2)).comp (ContinuousLinearMap.snd ℝ E E))+
      g p.2•((innerSL ℝ (londonAtomicGradient f p.1)).comp (ContinuousLinearMap.fst ℝ E E))) p at H
  rw [H.fderiv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change f p.1*⟪londonAtomicGradient g p.2,q.2⟫_ℝ+g p.2*⟪londonAtomicGradient f p.1,q.1⟫_ℝ=_
  ring

/-- Exact full six-coordinate physical graph readout of a literal
compact pair tensor, with independent support radii; its form-domain
membership uses the two actual local balls. -/
theorem actual_london_compact_odd_pair_tensor_graph (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hF:HasCompactSupport f)(hG:HasCompactSupport g)
    (r s L R:ℝ)(hr:0≤r)(hrL:r<L)(hsR:s<R)
    (hSuppF:∀x:E,r≤‖x‖→f x=0)(hSuppG:∀x:E,s≤‖x‖→g x=0)
    (hOddF:∀x:E,f (-x)= -f x)(hOddG:∀x:E,g (-x)= -g x):
    let ψ:=londonCompactAtomicTensor f g hf hg r s hr hSuppF hSuppG hOddF hOddG
    let z:LondonOddH μ hDim b:=londonActualCompactEnergyEmbed ψ
    z∈londonOddDirichletSubspace μ hDim b L R ∧
      londonEnergyPhysicalGraph z=londonPairTensorGraph μ b (londonAtomicLiteralGraph μ f hf hF) (londonAtomicLiteralGraph μ g hg hG):=by
  intro ψ z
  let w:LondonEnergyCarrier μ hDim b:=⟨london_compact_pair_to_core ψ⟩
  have hw:w∈londonOddDirichletCore μ hDim b L R:=by
    refine ⟨r,s,hrL,hsR,?_ ,?_⟩
    · intro x y hx
      change f x*g y=0
      rw [hSuppF _ hx,zero_mul]
    · intro x y hy
      change f x*g y=0
      rw [hSuppG _ hy,mul_zero]
  refine ⟨Submodule.le_topologicalClosure _ ⟨w,hw,rfl⟩,?_⟩
  change londonEnergyPhysicalGraph (londonEnergyCompletionEmbed w)=_
  rw [london_energy_graph_core_exact]
  let u:=londonAtomicLiteralGraph μ f hf hF
  let v:=londonAtomicLiteralGraph μ g hg hG
  change londonLiteralPairGraph w=londonPairTensorGraph μ b u v
  let LpF:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hF
  let LpG:MemLp g 2 μ:=hg.continuous.memLp_of_hasCompactSupport hG
  have hFae:∀ᵐp:E×E ∂μ.prod μ,u.1 p.1=f p.1:=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae LpF.coeFn_toLp
  have hGae:∀ᵐp:E×E ∂μ.prod μ,v.1 p.2=g p.2:=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae LpG.coeFn_toLp
  have hDF(j:I):∀ᵐp:E×E ∂μ.prod μ,londonAtomicComponent μ (b j) u.2 p.1=⟪b j,londonAtomicGradient f p.1⟫_ℝ:=by
    have h:=london_atomic_component_ae μ (b j) u.2
    have h' := (london_atomic_grad_memLp μ f hf hF).coeFn_toLp
    have H:∀ᵐx:E ∂μ,londonAtomicComponent μ (b j) u.2 x=⟪b j,londonAtomicGradient f x⟫_ℝ:=by
      filter_upwards [h,h'] with p h1 h2
      change u.2 p=londonAtomicGradient f p at h2
      rw [h1,h2]
    exact (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae H
  have hDG(j:I):∀ᵐp:E×E ∂μ.prod μ,londonAtomicComponent μ (b j) v.2 p.2=⟪b j,londonAtomicGradient g p.2⟫_ℝ:=by
    have h:=london_atomic_component_ae μ (b j) v.2
    have h' := (london_atomic_grad_memLp μ g hg hG).coeFn_toLp
    have H:∀ᵐx:E ∂μ,londonAtomicComponent μ (b j) v.2 x=⟪b j,londonAtomicGradient g x⟫_ℝ:=by
      filter_upwards [h,h'] with p h1 h2
      change v.2 p=londonAtomicGradient g p at h2
      rw [h1,h2]
    exact (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae H
  apply Prod.ext
  · change londonCoreL2 w=londonL2Tensor μ u.1 v.1
    apply Lp.ext
    filter_upwards [(london_core_mass_memLp w.core).coeFn_toLp,london_l2_tensor_ae μ u.1 v.1,hFae,hGae] with p h1 h2 h3 h4
    change (londonCoreL2 w) p=londonL2Tensor μ u.1 v.1 p
    change (londonCoreL2 w) p=w.core.val p at h1
    rw [h1,h2,h3,h4]
    rfl
  · apply Prod.ext
    · funext j
      change londonCoreDirL2 w j true=londonL2Tensor μ (londonAtomicComponent μ (b j) u.2) v.1
      apply Lp.ext
      filter_upwards [(london_core_dir_memLp w j true).coeFn_toLp,london_l2_tensor_ae μ (londonAtomicComponent μ (b j) u.2) v.1,hDF j,hGae] with p h1 h2 h3 h4
      change (londonCoreDirL2 w j true) p=londonL2Tensor μ (londonAtomicComponent μ (b j) u.2) v.1 p
      change (londonCoreDirL2 w j true) p=fderiv ℝ w.core.val p (londonCoreDirection b j true) at h1
      rw [h1,h2,h3,h4]
      change fderiv ℝ (fun p:E×E=>f p.1*g p.2) p (b j,0)=⟪b j,londonAtomicGradient f p.1⟫_ℝ*g p.2
      rw [london_fderiv_tensor f g hf hg]
      simp only [inner_zero_right,mul_zero,add_zero]
      rw [real_inner_comm]
    · funext j
      change londonCoreDirL2 w j false=londonL2Tensor μ u.1 (londonAtomicComponent μ (b j) v.2)
      apply Lp.ext
      filter_upwards [(london_core_dir_memLp w j false).coeFn_toLp,london_l2_tensor_ae μ u.1 (londonAtomicComponent μ (b j) v.2),hFae,hDG j] with p h1 h2 h3 h4
      change (londonCoreDirL2 w j false) p=londonL2Tensor μ u.1 (londonAtomicComponent μ (b j) v.2) p
      change (londonCoreDirL2 w j false) p=fderiv ℝ w.core.val p (londonCoreDirection b j false) at h1
      rw [h1,h2,h3,h4]
      change fderiv ℝ (fun p:E×E=>f p.1*g p.2) p (0,b j)=f p.1*⟪b j,londonAtomicGradient g p.2⟫_ℝ
      rw [london_fderiv_tensor f g hf hg]
      simp only [inner_zero_right,zero_mul,zero_add]
      rw [real_inner_comm]
#print axioms actual_london_compact_odd_pair_tensor_graph
end
end LondonLower
