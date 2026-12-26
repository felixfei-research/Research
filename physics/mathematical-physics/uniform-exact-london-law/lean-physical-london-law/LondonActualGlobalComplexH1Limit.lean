import LondonActualGlobalSpinDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]
variable {I:Type*}[Fintype I]
lemma london_L2_square_limit_complex
    (f:X→ℂ)(hf:MemLp f 2 ν)(g:ℕ→X→ℂ)(hg:∀n,MemLp (g n) 2 ν)
    (h:Tendsto (fun n=>∫x,‖g n x-f x‖^2 ∂ν) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖g n x‖^2 ∂ν) atTop (𝓝 (∫x,‖f x‖^2 ∂ν)):=by
  let F:=hf.toLp _
  let G:=fun n=>(hg n).toLp _
  have hNorm (u:X→ℂ)(hu:MemLp u 2 ν):‖hu.toLp _‖^2=∫x,‖u x‖^2 ∂ν:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  have hG:Tendsto G atTop (𝓝 F):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hEq(n:ℕ):‖G n-F‖=Real.sqrt (∫x,‖g n x-f x‖^2 ∂ν):=by
      unfold G F
      rw [←MemLp.toLp_sub]
      have H:=hNorm (g n-f) ((hg n).sub hf)
      change ‖((hg n).sub hf).toLp _‖^2=∫x,‖g n x-f x‖^2 ∂ν at H
      rw [←H,Real.sqrt_sq (norm_nonneg _)]
    simpa only [hEq,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
  have H:=hG.norm.pow 2
  rw [show ‖F‖^2=∫x,‖f x‖^2 ∂ν from hNorm f hf] at H
  simpa only [show ∀n,‖G n‖^2=∫x,‖g n x‖^2 ∂ν from fun n=>hNorm (g n) (hg n)] using H

lemma london_reim_L2_error_limit (f:X→ℂ)(hf:MemLp f 2 ν)(g:ℕ→X→ℂ)(hg:∀n,MemLp (g n) 2 ν)
    (h:Tendsto (fun n=>∫x,‖g n x-f x‖^2 ∂ν) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,((g n x).re-(f x).re)^2 ∂ν) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫x,((g n x).im-(f x).im)^2 ∂ν) atTop (𝓝 0):=by
  have hp(n:ℕ):Integrable (fun x=>‖g n x-f x‖^2) ν:=((hg n).sub hf).norm.integrable_sq
  have hR(n:ℕ):Integrable (fun x=>((g n x).re-(f x).re)^2) ν:=
    (Complex.reCLM.comp_memLp' ((hg n).sub hf)).integrable_sq
  have hM(n:ℕ):Integrable (fun x=>((g n x).im-(f x).im)^2) ν:=
    (Complex.imCLM.comp_memLp' ((hg n).sub hf)).integrable_sq
  constructor
  · apply squeeze_zero (fun n=>integral_nonneg (fun x=>sq_nonneg _)) ?_ h
    intro n;apply integral_mono (hR n) (hp n)
    intro x;change ((g n x).re-(f x).re)^2≤‖g n x-f x‖^2;rw [←Complex.sub_re,london_complex_norm_sq_real_imag];nlinarith only [sq_nonneg (g n x-f x).im]
  · apply squeeze_zero (fun n=>integral_nonneg (fun x=>sq_nonneg _)) ?_ h
    intro n;apply integral_mono (hM n) (hp n)
    intro x;change ((g n x).im-(f x).im)^2≤‖g n x-f x‖^2;rw [←Complex.sub_im,london_complex_norm_sq_real_imag];nlinarith only [sq_nonneg (g n x-f x).re]

/-- Complex-valued genuine weighted H¹ form convergence, including the
singular multiplier readout of the arbitrary weak limiting wave. -/
theorem actual_london_complex_weighted_H1_limit (W:X→ℝ)(hW:Measurable W)(h0:∀x,0≤W x)
    (v:I→X)(hCore:∀g:X→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      Integrable (fun x=>W x*(g x)^2) ν∧
      (∫x,W x*(g x)^2 ∂ν)≤(∑i:I,∫x,(fderiv ℝ g x (v i))^2 ∂ν)+(∫x,(g x)^2 ∂ν))
    (f:X→ℂ)(hf:MemLp f 2 ν)(D:I→X→ℂ)(hD:∀i,MemLp (D i) 2 ν)
    (g:ℕ→X→ℂ)(hg:∀n,ContDiff ℝ 1 (g n))(hgS:∀n,HasCompactSupport (g n))
    (hF:Tendsto (fun n:ℕ=>∫x,‖g n x-f x‖^2 ∂ν) atTop (𝓝 0))
    (hG:∀i:I,Tendsto (fun n:ℕ=>∫x,‖fderiv ℝ (g n) x (v i)-D i x‖^2 ∂ν) atTop (𝓝 0)):
    Integrable (fun x=>W x*‖f x‖^2) ν ∧
      Tendsto (fun n:ℕ=>∫x,W x*‖g n x‖^2 ∂ν) atTop (𝓝 (∫x,W x*‖f x‖^2 ∂ν)):=by
  have hgL(n:ℕ):MemLp (g n) 2 ν:=(hg n).continuous.memLp_of_hasCompactSupport (hgS n)
  have hgD(n:ℕ)(i:I):MemLp (fun x=>fderiv ℝ (g n) x (v i)) 2 ν:=
    ((hg n).continuous_fderiv le_rfl |>.clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hgS n).fderiv ℝ |>.comp_left (g:=fun A:X→L[ℝ]ℂ=>A (v i)) (by simp))
  have hA:=london_reim_L2_error_limit ν f hf g hgL hF
  have hB(i:I):=london_reim_L2_error_limit ν (D i) (hD i) (fun n x=>fderiv ℝ (g n) x (v i)) (fun n=>hgD n i) (hG i)
  have hR(n:ℕ):ContDiff ℝ 1 (fun x=>(g n x).re):=Complex.reCLM.contDiff.comp (hg n)
  have hM(n:ℕ):ContDiff ℝ 1 (fun x=>(g n x).im):=Complex.imCLM.contDiff.comp (hg n)
  have hRS(n:ℕ):HasCompactSupport (fun x=>(g n x).re):=(hgS n).comp_left (g:=Complex.re) (by simp)
  have hMS(n:ℕ):HasCompactSupport (fun x=>(g n x).im):=(hgS n).comp_left (g:=Complex.im) (by simp)
  have hDR(i:I):Tendsto (fun n=>∫x,(fderiv ℝ (fun y=>(g n y).re) x (v i)-(D i x).re)^2 ∂ν) atTop (𝓝 0):=by
    simp_rw [show ∀n x,fderiv ℝ (fun y=>(g n y).re) x (v i)=(fderiv ℝ (g n) x (v i)).re from fun n x=>(london_complex_fderiv_parts (g n) (hg n) x (v i)).1.symm]
    exact (hB i).1
  have hDM(i:I):Tendsto (fun n=>∫x,(fderiv ℝ (fun y=>(g n y).im) x (v i)-(D i x).im)^2 ∂ν) atTop (𝓝 0):=by
    simp_rw [show ∀n x,fderiv ℝ (fun y=>(g n y).im) x (v i)=(fderiv ℝ (g n) x (v i)).im from fun n x=>(london_complex_fderiv_parts (g n) (hg n) x (v i)).2.symm]
    exact (hB i).2
  have HR:=actual_london_weighted_H1_limit ν W hW h0 v hCore
    (fun x=>(f x).re) (Complex.reCLM.comp_memLp' hf) (fun i x=>(D i x).re) (fun i=>Complex.reCLM.comp_memLp' (hD i))
    (fun n x=>(g n x).re) hR hRS hA.1 hDR
  have HM:=actual_london_weighted_H1_limit ν W hW h0 v hCore
    (fun x=>(f x).im) (Complex.imCLM.comp_memLp' hf) (fun i x=>(D i x).im) (fun i=>Complex.imCLM.comp_memLp' (hD i))
    (fun n x=>(g n x).im) hM hMS hA.2 hDM
  simp_rw [london_complex_norm_sq_real_imag,mul_add]
  refine ⟨HR.1.add HM.1,?_⟩
  rw [integral_add HR.1 HM.1]
  have HE(n:ℕ):(∫x,W x*(g n x).re^2+W x*(g n x).im^2 ∂ν)=
      (∫x,W x*(g n x).re^2 ∂ν)+(∫x,W x*(g n x).im^2 ∂ν):=
    integral_add (hCore _ (hR n) (hRS n)).1 (hCore _ (hM n) (hMS n)).1
  simpa only [HE] using HR.2.add HM.2

#print axioms london_L2_square_limit_complex
#print axioms actual_london_complex_weighted_H1_limit
end
end LondonLower
