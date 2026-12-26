import LondonActualGlobalCommonH1Approx
import LondonActualAtomicCoulombClosed
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {I S:Type*}[Fintype I][DecidableEq I][Fintype S][DecidableEq S]

/-- Quantitative Coulomb form continuity on a translated one-particle
compact core, obtained from the previously verified hydrogen square
identity. The center is arbitrary and the bound independent of it. -/
theorem actual_london_atomic_translated_Coulomb_bound (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(a:E):
    (∫x,londonCoulombKernel x a*(f x)^2 ∂μ)≤
      ((∑j:I,∫x,(fderiv ℝ f x (b j))^2 ∂μ)+(∫x,(f x)^2 ∂μ))/2:=by
  let G:=fun x:E=>f (x+a)
  have hG:ContDiff ℝ 1 G:=hf.comp (contDiff_id.add contDiff_const)
  have hGS:HasCompactSupport G:=hS.comp_homeomorph (Homeomorph.addRight a)
  have hV:=london_atomic_form_core_energy_decomp μ hDim b G hG hGS
  dsimp only at hV
  have hE:0≤londonAtomicGraphEnergy μ (londonAtomicLiteralGraph μ G hG hGS):=by unfold londonAtomicGraphEnergy;positivity
  rw [london_atomic_coulomb_core_norm μ hDim G hG hGS] at hV
  unfold londonAtomicLiteralGraph at hV
  rw [london_atomic_l2_norm_sq μ,london_atomic_l2_norm_sq μ] at hV
  simp_rw [Real.norm_eq_abs,sq_abs] at hV
  have hGram(x:E):‖londonAtomicGradient G x‖^2=∑j:I,(fderiv ℝ G x (b j))^2:=by
    have H:=b.sum_sq_inner_left (londonAtomicGradient G x)
    simp_rw [londonAtomicGradient,InnerProductSpace.toDual_symm_apply] at H
    exact H.symm
  have hSlope(x:E)(j:I):fderiv ℝ G x (b j)=fderiv ℝ f (x+a) (b j):=by
    have H:=((hf.differentiable le_rfl) (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
    simpa [G] using congrArg (fun L:E→L[ℝ]ℝ=>L (b j)) H.fderiv
  have hRead:(∫x,‖londonAtomicGradient G x‖^2 ∂μ)=∑j:I,∫x,(fderiv ℝ f x (b j))^2 ∂μ:=by
    simp_rw [hGram,hSlope]
    rw [integral_finset_sum _]
    · apply Finset.sum_congr rfl
      intro j _
      exact integral_add_right_eq_self (μ:=μ) (fun x:E=>(fderiv ℝ f x (b j))^2) a
    · intro j _
      have H:=london_directional_fderiv_compact f hf hS (b j)
      exact ((H.1.memLp_of_hasCompactSupport H.2 : MemLp (fun x=>fderiv ℝ f x (b j)) 2 μ).integrable_sq).comp_add_right a
  have hMass:(∫x,(G x)^2 ∂μ)=∫x,(f x)^2 ∂μ:=integral_add_right_eq_self (μ:=μ) (fun x:E=>(f x)^2) a
  have hPot:(∫x,‖x‖⁻¹*(G x)^2 ∂μ)=∫x,londonCoulombKernel x a*(f x)^2 ∂μ:=by
    rw [←integral_add_right_eq_self (μ:=μ) (g:=a) (f:=fun x=>londonCoulombKernel x a*(f x)^2)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by change ‖x‖⁻¹*f (x+a)^2=‖x+a-a‖⁻¹*f (x+a)^2;rw [add_sub_cancel_right])
  rw [hRead,hMass,hPot] at hV
  unfold londonAtomicLiteralGraph at hE
  linarith only [hV,hE]

lemma london_many_real_directional_memLp (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:S)(v:E):
    MemLp (fun x=>fderiv ℝ F x (Pi.single i v)) 2 (londonManyMeasure μ S):=by
  have H:=london_directional_fderiv_compact F hF hFS (Pi.single i v)
  exact H.1.memLp_of_hasCompactSupport H.2

/-- Uniform Coulomb L² multiplier estimate for a moving center which
depends measurably on all spectator coordinates. This simultaneously
covers fixed-nucleus attraction and arbitrary electron pairs. -/
theorem actual_london_moving_Coulomb_core_bound (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:S)
    (c:(LondonExceptOne i→E)→E)(hc:Measurable c):
    let sp:=londonSingleCoordinateSplit (X:=E) i
    let ν:=londonManyMeasure μ S
    let W:=fun q:S→E=>londonCoulombKernel (q i) (c (sp q).2)
    (∫q,W q*(F q)^2 ∂ν)≤
      ((∑j:I,∫q,(fderiv ℝ F q (Pi.single i (b j)))^2 ∂ν)+(∫q,(F q)^2 ∂ν))/2:=by
  intro sp ν W
  let ρ:=londonManyMeasure μ (LondonExceptOne i)
  have hsp:MeasurePreserving sp ν (μ.prod ρ):=london_single_coordinate_split_preserving μ i
  let A:=fun q:S→E=>W q*(F q)^2
  let B:=fun q:S→E=>((∑j:I,(fderiv ℝ F q (Pi.single i (b j)))^2)+(F q)^2)/2
  have hA:Integrable A ν:=(actual_london_compact_coordinate_coulomb μ hDim F hF.continuous hFS i c hc).1
  have hF2:Integrable (fun q:S→E=>(F q)^2) ν:=
    (hF.continuous.memLp_of_hasCompactSupport hFS:MemLp F 2 ν).integrable_sq
  have hD2(j:I):Integrable (fun q:S→E=>(fderiv ℝ F q (Pi.single i (b j)))^2) ν:=
    (london_many_real_directional_memLp μ F hF hFS i (b j)).integrable_sq
  have hK:Integrable (fun q:S→E=>∑j:I,(fderiv ℝ F q (Pi.single i (b j)))^2) ν:=
    integrable_finset_sum _ (fun j _=>hD2 j)
  have hB:Integrable B ν:=(hK.add hF2).div_const _
  let A':=A ∘ sp.symm
  let B':=B ∘ sp.symm
  have hA':Integrable A' (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hA
  have hB':Integrable B' (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hB
  obtain ⟨T,hT,hSupp⟩:=london_many_compact_radius F hFS
  have hSlice(z:LondonExceptOne i→E):(∫t:E,A' (t,z) ∂μ)≤∫t:E,B' (t,z) ∂μ:=by
    let f:=fun t:E=>F (sp.symm (t,z))
    have hf:ContDiff ℝ 1 f:=london_many_slice_smooth F hF i z
    have Hcoord(t:E):(sp.symm (t,z)) i=t:=congrArg Prod.fst (sp.apply_symm_apply (t,z))
    have hfs:HasCompactSupport f:=HasCompactSupport.intro (isCompact_closedBall (0:E) T) (fun t ht=>hSupp _ i (by
      rw [Hcoord];exact le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using ht)))
    have H:=actual_london_atomic_translated_Coulomb_bound μ hDim b f hf hfs (c z)
    have hAE:∀t:E,A' (t,z)=londonCoulombKernel t (c z)*(f t)^2:=by
      intro t
      change londonCoulombKernel ((sp.symm (t,z)) i) (c (sp (sp.symm (t,z))).2)*(F (sp.symm (t,z)))^2=londonCoulombKernel t (c z)*(f t)^2
      rw [sp.apply_symm_apply,Hcoord]
    have hDer(t:E)(j:I):fderiv ℝ f t (b j)=fderiv ℝ F (sp.symm (t,z)) (Pi.single i (b j)):=by
      have hG:=london_many_slice_gradient F hF i z t
      change londonAtomicGradient f t=londonManyPartialGrad F i (sp.symm (t,z)) at hG
      have hh:=congrArg (fun x:E=>⟪x,b j⟫_ℝ) hG
      unfold londonAtomicGradient londonManyPartialGrad at hh
      simp only [InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply] at hh
      exact hh
    have hBRead:(fun t:E=>B' (t,z))=(fun t:E=>((∑j:I,(fderiv ℝ f t (b j))^2)+(f t)^2)/2):=by
      funext t
      change ((∑j:I,(fderiv ℝ F (sp.symm (t,z)) (Pi.single i (b j)))^2)+(f t)^2)/2=((∑j:I,(fderiv ℝ f t (b j))^2)+(f t)^2)/2
      simp_rw [hDer]
    simp_rw [hAE,hBRead]
    have hD(j:I):Integrable (fun t:E=>(fderiv ℝ f t (b j))^2) μ:=by
      have HD:=london_directional_fderiv_compact f hf hfs (b j)
      exact (HD.1.memLp_of_hasCompactSupport HD.2:MemLp _ 2 μ).integrable_sq
    have hf2:Integrable (fun t:E=>(f t)^2) μ:=(hf.continuous.memLp_of_hasCompactSupport hfs:MemLp f 2 μ).integrable_sq
    rw [integral_div,integral_add (integrable_finset_sum _ (fun j _=>hD j)) hf2,integral_finset_sum _ (fun j _=>hD j)]
    exact H
  have H0:(∫z,∫t:E,A' (t,z) ∂μ ∂ρ)≤∫z,∫t:E,B' (t,z) ∂μ ∂ρ:=
    integral_mono hA'.integral_prod_right hB'.integral_prod_right hSlice
  rw [←integral_prod_symm _ hA',←integral_prod_symm _ hB'] at H0
  have hAR:(∫p:E×(LondonExceptOne i→E),A' p ∂μ.prod ρ)=∫q:S→E,A q ∂ν:=
    (MeasurePreserving.symm sp hsp).integral_comp' A
  have hBR:(∫p:E×(LondonExceptOne i→E),B' p ∂μ.prod ρ)=∫q:S→E,B q ∂ν:=
    (MeasurePreserving.symm sp hsp).integral_comp' B
  rw [hAR,hBR] at H0
  unfold B at H0
  rw [integral_div,integral_add hK hF2,integral_finset_sum _ (fun j _=>hD2 j)] at H0
  exact H0

#print axioms actual_london_atomic_translated_Coulomb_bound
#print axioms actual_london_moving_Coulomb_core_bound
end
end LondonLower
