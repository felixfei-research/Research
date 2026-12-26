import LondonActualAtomicNormalizedGraph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonAtomicExcitedMass (hDim:Module.finrank ℝ E=3)(u:Lp ℝ 2 μ):ℝ:=
  ‖u‖^2-⟪u,londonAtomicGroundL2 μ hDim⟫_ℝ^2

def londonAtomicShellExpectation (W:E→ℝ)(u:Lp ℝ 2 μ):ℝ:=
  ∫x:E,W x*(u x)^2 ∂μ

lemma london_atomic_shell_integrable (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hBound:∀x,0≤W x ∧ W x≤δ)(u:Lp ℝ 2 μ):
    Integrable (fun x:E=>W x*(u x)^2) μ:=by
  have hU:=(Lp.memLp u).integrable_sq
  apply (hU.const_mul δ).mono' (hW.aestronglyMeasurable.mul hU.1)
  filter_upwards [] with x
  change ‖W x*(u x)^2‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hBound x).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hBound x).2 (sq_nonneg _)

lemma london_atomic_projection_excited_identity (hDim:Module.finrank ℝ E=3)(u:Lp ℝ 2 μ):
    ‖u-⟪u,londonAtomicGroundL2 μ hDim⟫_ℝ • londonAtomicGroundL2 μ hDim‖^2=londonAtomicExcitedMass μ hDim u:=by
  let g:=londonAtomicGroundL2 μ hDim
  let a:ℝ:=⟪u,g⟫_ℝ
  have hg:‖g‖=1:=london_atomic_ground_l2_norm μ hDim
  have H:=norm_sub_sq_real u (a•g)
  rw [norm_smul,Real.norm_eq_abs,hg,mul_one,real_inner_smul_right,sq_abs] at H
  change ‖u-a•g‖^2=‖u‖^2-a^2
  unfold a
  linarith only [H]

lemma london_atomic_norm_coe_sq (u:Lp ℝ 2 μ):
    (∫x:E,(u x)^2 ∂μ)=‖u‖^2:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

/-- True shifted atomic expectation in a bounded nonnegative radial
shell; actual ground compression and excitation L² projection control
the cost, with no spectral assumption beyond the proven closed gap. -/
theorem actual_london_atomic_shell_energy_bound (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀W:E→ℝ,Measurable W→∀δ:ℝ,0≤δ→δ≤γ/4→
      (∀x:E,0≤W x ∧ W x≤δ)→∀u:LondonAtomicH1Graph μ,u∈londonAtomicClosedH1Set μ→
      londonAtomicGraphEnergy μ u-londonAtomicShellExpectation μ W u.1≥
        (γ/2)*londonAtomicExcitedMass μ hDim u.1-
          2*londonAtomicShellExpectation μ W (londonAtomicGroundL2 μ hDim)*‖u.1‖^2:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_closed_atomic_positive_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro W hW δ hδ hδγ hBound u hu
  let g:=londonAtomicGroundL2 μ hDim
  let a:ℝ:=⟪u.1,g⟫_ℝ
  let d:=u.1-a•g
  let Z:=londonAtomicExcitedMass μ hDim u.1
  have hG:‖g‖=1:=london_atomic_ground_l2_norm μ hDim
  have hMass:‖d‖^2=Z:=london_atomic_projection_excited_identity μ hDim u.1
  have hZ:0≤Z:=hMass ▸ sq_nonneg _
  have hA:|a|≤‖u.1‖:=by simpa [a,hG] using abs_real_inner_le_norm u.1 g
  have hA2:a^2≤‖u.1‖^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) hA 2
    simpa [sq_abs] using H
  have hU2:=london_atomic_shell_integrable μ W hW hδ hBound u.1
  have hG2:=london_atomic_shell_integrable μ W hW hδ hBound g
  have hD2:=london_atomic_shell_integrable μ W hW hδ hBound d
  have hB:∀ᵐ x:E ∂μ,(u.1 x)^2≤2*(d x)^2+2*a^2*(g x)^2:=by
    filter_upwards [Lp.coeFn_sub u.1 (a•g),Lp.coeFn_smul a g] with x hd hg
    change d x=u.1 x-(a•g) x at hd
    rw [hg,Pi.smul_apply,smul_eq_mul] at hd
    have hUeq:u.1 x=d x+a*g x:=by linarith only [hd]
    rw [hUeq]
    nlinarith only [sq_nonneg (d x-a*g x)]
  have hC:∀ᵐ x:E ∂μ,W x*(u.1 x)^2≤2*(W x*(d x)^2)+(2*a^2)*(W x*(g x)^2):=by
    filter_upwards [hB] with x hx
    have H:=mul_le_mul_of_nonneg_left hx (hBound x).1
    nlinarith only [H]
  have H:=integral_mono_ae hU2 ((hD2.const_mul 2).add (hG2.const_mul (2*a^2))) hC
  simp only [Pi.add_apply] at H
  rw [integral_add (hD2.const_mul 2) (hG2.const_mul (2*a^2)),integral_const_mul,integral_const_mul] at H
  have hD: (∫x:E,W x*(d x)^2 ∂μ)≤δ*Z:=by
    have H:=integral_mono hD2 ((Lp.memLp d).integrable_sq.const_mul δ)
      (fun x=>mul_le_mul_of_nonneg_right (hBound x).2 (sq_nonneg (d x)))
    rw [integral_const_mul,london_atomic_norm_coe_sq μ d,hMass] at H
    exact H
  have hG0:0≤∫x:E,W x*(g x)^2 ∂μ:=integral_nonneg (fun x=>mul_nonneg (hBound x).1 (sq_nonneg _))
  have hGP:=mul_le_mul_of_nonneg_right hA2 hG0
  have hQ:=hGap u hu
  change γ*Z≤londonAtomicGraphEnergy μ u at hQ
  unfold londonAtomicShellExpectation
  change londonAtomicGraphEnergy μ u-(∫x:E,W x*(u.1 x)^2 ∂μ)≥γ/2*Z-2*(∫x:E,W x*(g x)^2 ∂μ)*‖u.1‖^2
  have hExc:=mul_le_mul_of_nonneg_right hδγ hZ
  linarith only [hQ,hExc,hGP,H,hD]

/-- Explicit physical hydrogen tail controls the real shell ground
expectation, hence the scalar term in the preceding uniform bound. -/
theorem actual_london_atomic_shell_ground_tail (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){δ r:ℝ}(hδ:0≤δ)(hr:0≤r)
    (hBound:∀x,0≤W x ∧ W x≤δ)(hInner:∀x:E,‖x‖≤r→W x=0):
    londonAtomicShellExpectation μ W (londonAtomicGroundL2 μ hDim)≤
      δ*(2*r^2+2*r+1)*Real.exp (-2*r):=by
  let g:=londonAtomicGroundL2 μ hDim
  let B:=closedBall (0:E) r
  let H:=Bᶜ.indicator (fun x=>(londonHydrogenOrbital μ x)^2)
  have hHi:Integrable H μ:=((actual_london_hydrogen_normalized_density μ hDim).1).indicator measurableSet_closedBall.compl
  have hWg:=london_atomic_shell_integrable μ W hW hδ hBound g
  have hPoint:∀ᵐx:E ∂μ,W x*(g x)^2≤δ*H x:=by
    filter_upwards [(londonAtomicGroundMemLp μ hDim).coeFn_toLp] with x hx
    change g x=londonHydrogenOrbital μ x at hx
    rw [hx]
    by_cases hb:x∈B
    · have hrx:‖x‖≤r:=by simpa [B,mem_closedBall,dist_zero_right] using hb
      unfold H
      rw [indicator_of_notMem (show x∉Bᶜ by simpa using hb),hInner x hrx,zero_mul,mul_zero]
    · unfold H
      rw [indicator_of_mem (show x∈Bᶜ from hb)]
      exact mul_le_mul_of_nonneg_right (hBound x).2 (sq_nonneg _)
  have H0:=integral_mono_ae hWg (hHi.const_mul δ) hPoint
  rw [integral_const_mul] at H0
  have Htail:(∫x:E,H x ∂μ)=(2*r^2+2*r+1)*Real.exp (-2*r):=(actual_london_hydrogen_normalized_spatial_tail μ hDim hr).2
  rw [Htail] at H0
  unfold londonAtomicShellExpectation
  exact H0.trans_eq (by ring)

#print axioms actual_london_atomic_shell_energy_bound
#print axioms actual_london_atomic_shell_ground_tail
end
end LondonLower
