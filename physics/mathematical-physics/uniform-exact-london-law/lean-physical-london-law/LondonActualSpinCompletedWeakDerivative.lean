import LondonActualSpinEnergyReadouts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable {μ:Measure LondonSpace}[IsAddHaarMeasure μ]
variable {hDim:finrank ℝ LondonSpace=3}{b:OrthonormalBasis (Fin 3) ℝ LondonSpace}{y:S→LondonSpace}

def londonSpinLpPartCLM (μ:Measure LondonSpace)[IsAddHaarMeasure μ](r:Bool):
    Lp ℂ 2 (londonManyMeasure μ S)→L[ℝ] Lp ℝ 2 (londonManyMeasure μ S):=
  if r then Complex.reCLM.compLpL 2 _ else Complex.imCLM.compLpL 2 _

lemma londonSpinLpPart_ae (r:Bool)(g:Lp ℂ 2 (londonManyMeasure μ S)):
    ∀ᵐq ∂londonManyMeasure μ S,londonSpinLpPartCLM μ r g q=(if r then (g q).re else (g q).im):=by
  cases r
  · simpa only [londonSpinLpPartCLM,Bool.false_eq_true,if_false] using Complex.imCLM.coeFn_compLpL g
  · simpa only [londonSpinLpPartCLM,if_true] using Complex.reCLM.coeFn_compLpL g

lemma londonSpinRealL2Inner {f g:(S→LondonSpace)→ℝ}
    (hf:MemLp f 2 (londonManyMeasure μ S))(hg:MemLp g 2 (londonManyMeasure μ S)):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫q,f q*g q∂londonManyMeasure μ S:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with q hq hq'
  rw [hq,hq'];simp [RCLike.inner_apply,mul_comm]

lemma londonSpinRealTestMemLp (φ:(S→LondonSpace)→ℝ)(hφ:ContDiff ℝ 1 φ)(hC:HasCompactSupport φ)(v:S→LondonSpace):
    MemLp φ 2 (londonManyMeasure μ S) ∧
      MemLp (fun q=>fderiv ℝ φ q v) 2 (londonManyMeasure μ S):=
  ⟨hφ.continuous.memLp_of_hasCompactSupport hC,
    ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hC.fderiv_apply ℝ v)⟩

lemma londonSpinTestLineDerivative (φ:(S→LondonSpace)→ℝ)(hφ:ContDiff ℝ 1 φ)(v q:S→LondonSpace):
    deriv (fun t:ℝ=>φ (q+t•v)) 0=fderiv ℝ φ q v:=by
  have hLine:HasDerivAt (fun t:ℝ=>q+t•v) v 0:=by
    simpa only [id_eq,one_smul,zero_add] using (hasDerivAt_const (x:=0) q).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hAt:HasFDerivAt φ (fderiv ℝ φ q) (q+(0:ℝ)•v):=by
    simpa only [zero_smul,add_zero] using (hφ.differentiable le_rfl q).hasFDerivAt
  exact (hAt.comp_hasDerivAt 0 hLine).deriv

lemma londonSpinCoreMass_ae (f:LondonCompactSpinCore A c)(σ:S→Fin 2):
    ∀ᵐq ∂londonManyMeasure μ S,londonCompactSpinMassLinear μ σ f q=f.val q σ:=
  ((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ)).coeFn_toLp
lemma londonSpinCoreGrad_ae (f:LondonCompactSpinCore A c)(σ:S→Fin 2)(i:S)(j:Fin 3):
    ∀ᵐq ∂londonManyMeasure μ S,londonCompactSpinGradLinear μ b σ i j f q=
      fderiv ℝ (fun x=>f.val x σ) q (Pi.single i (b j)):=
  ((londonCompactSpinCore_weak μ b f).slopes_memLp σ i j).coeFn_toLp

/-- The full literal Cartesian weak derivative identity survives
completion; both real and imaginary components are actual L² classes. -/
theorem actual_london_spin_completed_weak_derivative
    (σ:S→Fin 2)(i:S)(j:Fin 3)(r:Bool)
    (φ:(S→LondonSpace)→ℝ)(hφ:ContDiff ℝ 1 φ)(hC:HasCompactSupport φ)
    (u:LondonSpinEnergyHilbert μ hDim b y A c):
    let T:=londonSpinRealTestMemLp (μ:=μ) φ hφ hC (Pi.single i (b j))
    ⟪T.1.toLp φ,londonSpinLpPartCLM μ r (londonSpinEnergyGrad σ i j u)⟫_ℝ =
      -⟪T.2.toLp (fun q=>fderiv ℝ φ q (Pi.single i (b j))),londonSpinLpPartCLM μ r (londonSpinEnergyMass σ u)⟫_ℝ:=by
  intro T
  let D:LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=londonSpinEnergyGrad σ i j
  let M:LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=londonSpinEnergyMass σ
  let L:=londonSpinLpPartCLM (S:=S) μ r
  let p:=T.1.toLp φ
  let v:S→LondonSpace:=Pi.single i (b j)
  let dp:=T.2.toLp (fun q=>fderiv ℝ φ q v)
  let e:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=londonSpinCompletionEmbed
  have hDense:DenseRange e:=Completion.denseRange_coe
  have hClosed:IsClosed {w:LondonSpinEnergyHilbert μ hDim b y A c|⟪p,L (D w)⟫_ℝ= -⟪dp,L (M w)⟫_ℝ}:=
    isClosed_eq (continuous_const.inner (L.continuous.comp D.continuous))
      (continuous_const.inner (L.continuous.comp M.continuous)).neg
  change ⟪p,L (D u)⟫_ℝ= -⟪dp,L (M u)⟫_ℝ
  refine hDense.induction_on u hClosed (fun f=>?_)
  change ⟪p,L (D (e f))⟫_ℝ= -⟪dp,L (M (e f))⟫_ℝ
  unfold D M e
  rw [londonSpinEnergyGrad_core,londonSpinEnergyMass_core]
  let U:=londonCompactSpinCore_weak μ b f.core
  let P:=fun z:ℂ=>if r then z.re else z.im
  have hM:MemLp (fun q=>P (f.core.val q σ)) 2 (londonManyMeasure μ S):=by
    cases r
    · exact Complex.imCLM.comp_memLp' (U.wave_memLp σ)
    · exact Complex.reCLM.comp_memLp' (U.wave_memLp σ)
  have hD:MemLp (fun q=>P (fderiv ℝ (fun x=>f.core.val x σ) q v)) 2 (londonManyMeasure μ S):=by
    cases r
    · exact Complex.imCLM.comp_memLp' (U.slopes_memLp σ i j)
    · exact Complex.reCLM.comp_memLp' (U.slopes_memLp σ i j)
  have hML:L (londonCompactSpinMassLinear μ σ f.core)=hM.toLp _:=by
    apply Lp.ext
    filter_upwards [londonSpinLpPart_ae (μ:=μ) r (londonCompactSpinMassLinear μ σ f.core),
      londonSpinCoreMass_ae (μ:=μ) f.core σ,hM.coeFn_toLp] with q h1 h2 h3
    exact h1.trans ((congrArg P h2).trans h3.symm)
  have hDL:L (londonCompactSpinGradLinear μ b σ i j f.core)=hD.toLp _:=by
    apply Lp.ext
    filter_upwards [londonSpinLpPart_ae (μ:=μ) r (londonCompactSpinGradLinear μ b σ i j f.core),
      londonSpinCoreGrad_ae (μ:=μ) (b:=b) f.core σ i j,hD.coeFn_toLp] with q h1 h2 h3
    exact h1.trans ((congrArg P h2).trans h3.symm)
  rw [hML,hDL]
  unfold p dp
  rw [londonSpinRealL2Inner,londonSpinRealL2Inner]
  have H:londonWeakDirectional (londonManyMeasure μ S) v (fun q=>P (f.core.val q σ))
    (fun q=>P (fderiv ℝ (fun x=>f.core.val x σ) q v)):=by
    cases r
    · exact U.weak_im σ i j
    · exact U.weak_re σ i j
  have HH:=H φ hφ hC
  simp_rw [londonSpinTestLineDerivative φ hφ v] at HH
  simpa only [mul_comm] using HH

lemma londonSpinGradPart_zero_of_mass_zero (u:LondonSpinEnergyHilbert μ hDim b y A c)(σ:S→Fin 2)
    (h:londonSpinEnergyMass σ u=0)(i:S)(j:Fin 3)(r:Bool):
    londonSpinLpPartCLM μ r (londonSpinEnergyGrad σ i j u)=0:=by
  let D:=londonSpinLpPartCLM μ r (londonSpinEnergyGrad σ i j u)
  by_contra hD
  have hp:0<‖D‖:=norm_pos_iff.mpr hD
  let ν:=londonManyMeasure μ S
  letI:ν.Regular:=MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  obtain ⟨φ,hφ,hC,hφLp,hNear⟩:=actual_london_smooth_compact_L2_dense ν D (‖D‖/2) (by positivity)
  have H:=actual_london_spin_completed_weak_derivative σ i j r φ hφ hC u
  dsimp only at H
  rw [h,map_zero,inner_zero_right,neg_zero] at H
  have hOrth:⟪hφLp.toLp φ,D⟫_ℝ=0:=H
  have hNorm:=norm_sub_sq_real D (hφLp.toLp φ)
  rw [show ⟪D,hφLp.toLp φ⟫_ℝ=⟪hφLp.toLp φ,D⟫_ℝ from real_inner_comm _ _,hOrth] at hNorm
  have H2:=pow_le_pow_left₀ (norm_nonneg _) hNear.le 2
  nlinarith only [hNorm,H2,sq_nonneg ‖hφLp.toLp φ‖,sq_pos_of_pos hp]

/-- Genuine absence of ghost vectors: all Cartesian derivatives vanish
if every physical spin-wave L² component vanishes. -/
theorem actual_london_spin_energy_mass_injective
    (u:LondonSpinEnergyHilbert μ hDim b y A c)(h:∀σ:S→Fin 2,londonSpinEnergyMass σ u=0):u=0:=by
  have hG(σ:S→Fin 2)(i:S)(j:Fin 3):londonSpinEnergyGrad σ i j u=0:=by
    let D:=londonSpinEnergyGrad σ i j u
    have hRe:=londonSpinGradPart_zero_of_mass_zero u σ (h σ) i j true
    have hIm:=londonSpinGradPart_zero_of_mass_zero u σ (h σ) i j false
    apply Lp.ext
    filter_upwards [londonSpinLpPart_ae (μ:=μ) true D,londonSpinLpPart_ae (μ:=μ) false D,
      Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=londonManyMeasure μ S),Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=londonManyMeasure μ S)] with q hr hi hz hc
    rw [hRe,hz] at hr
    rw [hIm,hz] at hi
    rw [hc]
    exact Complex.ext hr.symm hi.symm
  have H:=(actual_london_completed_spin_energy_bounds u).2
  simp [h,hG] at H
  exact H

#print axioms actual_london_spin_completed_weak_derivative
#print axioms actual_london_spin_energy_mass_injective
end
end LondonLower
