import ASEP1DPhysicalAxisModel
import ASEPGenericTwoAxisBlockWeak
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem actualPhysicalAxisGaussianData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement (embeddedSupport S) ρ (embeddedRate p)
    ∃c:ℝ, (1-ρ)*|meanJump S p|≤c∧0<c∧
      (∀k t,MemLp (F k t) 2 μ)∧(∀k,∀ᵐω∂μ,F k 0 ω=0)∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,F 0 (T*s) ω*F 0 (T*t) ω∂μ)) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      (∀m:ℕ,∀w:ℕ→NNReal,(∀i,w i≤1)→∀f:C(Fin m×Fin 2→ℝ,ℂ),∀M:ℝ,0≤M→(∀x,‖f x‖≤M)→
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun r:ℝ=>∫ω,f (asepScaledBlockIncrement F T m r ω)∂μ) atTop
        (𝓝 (∫x,f x∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix (Real.sqrt c) 0 0 (fun i:Fin m=>w i.val))))):=by
  intro μ F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨σ,hσ,hCov,hChar⟩:=actualPhysical_allTimeCovariance ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  let P:=fun t ω=>actualPhysicalCentered S ρ p ω t
  let c:ℝ:=ρ⁻¹^2*(σ+ρ*(1-ρ)*|a|)
  have hA:a=ρ*meanJump S p:=by unfold a taggedVelocity heightCharacteristic;ring
  have hc1:(1-ρ)*|meanJump S p|≤c:=by
    unfold c
    rw [hA,abs_mul,abs_of_nonneg hρ.le]
    have H:ρ⁻¹^2*(ρ*(1-ρ)*(ρ*|meanJump S p|))=(1-ρ)*|meanJump S p|:=by field_simp [hρ.ne']
    rw [mul_add,H]
    linarith [mul_nonneg (sq_nonneg ρ⁻¹) hσ]
  have hm':meanJump S p≠0:=by simpa [meanJump,mul_comm] using hm
  have hc:0<c:=lt_of_lt_of_le (mul_pos (sub_pos.mpr hρ1) (abs_pos.mpr hm')) hc1
  obtain ⟨hP,_,_,_⟩:=actualPhysicalTerminalL2Data ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  have h0:∀ᵐω∂μ,P 0 ω=0:=by
    filter_upwards [tagPosition_initial S ρ hρ hρ1 p hp] with ω hω
    simp [P,actualPhysicalCentered,hω]
  have hF0(t:NNReal)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):F 0 t ω=ρ⁻¹*P t ω:=embeddedCenteredAxis_scale S ρ hρ p t ω
  have hF1(t:NNReal)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):F 1 t ω=0:=embeddedCenteredAxis_one S ρ p t ω
  have hFL(k:Fin 2)(t:NNReal):MemLp (F k t) 2 μ:=by
    fin_cases k
    · convert (hP t).const_mul ρ⁻¹ using 1
      ext ω;exact hF0 t ω
    · convert (show MemLp (fun _=>(0:ℝ)) 2 μ from memLp_const _) using 1
      ext ω;exact hF1 t ω
  have hFzero(k:Fin 2):∀ᵐω∂μ,F k 0 ω=0:=by
    fin_cases k
    · filter_upwards [h0] with ω hw
      change F 0 0 ω=0
      rw [hF0,hw,mul_zero]
    · exact Eventually.of_forall (hF1 0)
  have hFCov(s t:NNReal):Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,F 0 (T*s) ω*F 0 (T*t) ω∂μ)) atTop (𝓝 (((min s t:NNReal):ℝ)*c)):=by
    have H:=(hCov s t).const_mul (ρ⁻¹^2)
    convert H using 1
    · ext T
      simp_rw [hF0]
      have he:(fun ω=>ρ⁻¹*P (T*s) ω*(ρ⁻¹*P (T*t) ω))=(fun ω=>ρ⁻¹^2*(P (T*s) ω*P (T*t) ω)):=by ext ω;ring
      rw [he,integral_const_mul];ring
    · unfold c a;congr 1;ring
  refine ⟨c,hc1,hc,hFL,hFzero,hFCov,?_⟩
  let cV:Fin 2→ℝ:=fun k=>if k=0 then c else 0
  have hcV:∀k,0≤cV k:=fun k=>by unfold cV;split_ifs <;> positivity
  have hMom(k:Fin 2):Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F k T ω)^2∂μ)) atTop (𝓝 (cV k)):=by
    fin_cases k
    · simpa [cV,pow_two] using hFCov 1 1
    · change Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F 1 T ω)^2∂μ)) atTop (𝓝 (cV 1))
      simp_rw [hF1,zero_pow (by norm_num:2≠0),integral_zero,mul_zero]
      change Tendsto (fun _:NNReal=>(0:ℝ)) atTop (𝓝 0)
      exact tendsto_const_nhds
  let U:ℂ:=(Real.sqrt c:ℂ)
  let V:ℂ:=0
  have hGram:∀x y:ℝ,(Real.sqrt c*x+0*y)^2+(0*y)^2=‖(x:ℂ)•U+(y:ℂ)•V‖^2:=by
    intro x y
    simp [U,V,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hc.le]
    ring
  have hCharF:∀m:ℕ,∀k l:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℝ=>∫ω,asepCharacteristicPhase (n⁻¹*(∑i∈Finset.range m,
          (k i*(F 0 ((n^2).toNNReal*T (i+1)) ω-F 0 ((n^2).toNNReal*T i) ω)+
           l i*(F 1 ((n^2).toNNReal*T (i+1)) ω-F 1 ((n^2).toNNReal*T i) ω))))∂μ) atTop
          (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*‖(k i:ℂ)•U+(l i:ℂ)•V‖^2)/2):ℂ)):=by
    intro m k l w hw T
    have H:=hChar m (fun i=>ρ⁻¹*k i) w
    have he(n:ℝ)(ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
        n⁻¹*(∑i∈Finset.range m,(k i*(F 0 ((n^2).toNNReal*T (i+1)) ω-F 0 ((n^2).toNNReal*T i) ω)+l i*(F 1 ((n^2).toNNReal*T (i+1)) ω-F 1 ((n^2).toNNReal*T i) ω)))=
        n⁻¹*(∑i∈Finset.range m,(ρ⁻¹*k i)*(P ((n^2).toNNReal*T (i+1)) ω-P ((n^2).toNNReal*T i) ω)):=by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hF0,hF0,hF1,hF1]
      ring
    have hVar:(∑i∈Finset.range m,(w i:ℝ)*‖(k i:ℂ)•U+(l i:ℂ)•V‖^2)=∑i∈Finset.range m,(w i:ℝ)*(ρ⁻¹*k i)^2*(σ+ρ*(1-ρ)*|a|):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←hGram]
      simp [mul_pow,Real.sq_sqrt hc.le]
      unfold c
      ring
    simpa only [he,hVar] using H
  exact asepGenericTwoAxisBlockWeak μ F hFL hFzero cV hcV hMom U V (Real.sqrt c) 0 0 hGram hCharF
#print axioms actualPhysicalAxisGaussianData
end
end ASEP1D
