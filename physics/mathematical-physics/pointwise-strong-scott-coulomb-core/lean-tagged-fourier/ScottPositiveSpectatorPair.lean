import ScottCompactGraphApprox

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem canonical_fft_integrable_from_lap (G T:Space→H)(hG:Integrable G)(hGL:MemLp G 2 volume)
    (hT:Integrable T)(hTL:MemLp T 2 volume)(hMult:∀ k,𝓕 T k=lapMultiplier k • 𝓕 G k):
    Integrable (𝓕 G) :=by
  have hP:=radianScale_pos
  have hFG:=actual_hilbert_plancherel G hG hGL
  have hFT:=actual_hilbert_plancherel T hT hTL
  have hM:∀ k:Space,‖𝓕 T k‖=radianScale^2*lapAmp (𝓕 G) k:=by
    intro k
    rw [hMult,norm_smul,Real.norm_of_nonneg (by unfold lapMultiplier; positivity),lapMultiplier,lapAmp,radianScale]
    ring
  have hFGL:MemLp (lapAmp (𝓕 G)) 2 volume:=by
    convert (hFT.1.norm.const_mul ((radianScale^2)⁻¹)) using 1
    funext k
    rw [hM,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hP.ne'),one_mul]
  exact amp_integrable _ hFG.1.1 (weighted_from_two_memLp _ hFG.1 hFGL)

theorem inverse_fourier_commutes_bounded (B:H→L[ℂ] H)(F:Space→H)(hF:Integrable F)(x:Space):
    𝓕⁻ (fun k=>B (F k)) x=B (𝓕⁻ F x) :=by
  rw [actual_inverse_phase,actual_inverse_phase,←B.integral_comp_comm (inverse_phase_integrable F hF x)]
  congr 1
  funext k
  rw [map_smul]

/-- The actual tag Laplacian pairs nonnegatively with an arbitrary
bounded positive spectator operator. This uses the proven Hilbert
Fourier relation, not a sign assumption for the integrated pairing. -/
theorem positive_bounded_spectator_pair (G T:Space→H)(B:H→L[ℂ] H)
    (hB:∀ z,0≤(⟪z,B z⟫_ℂ).re)
    (hG:Integrable G)(hGL:MemLp G 2 volume)(hT:Integrable T)(hTL:MemLp T 2 volume)
    (hMult:∀ k,𝓕 T k=lapMultiplier k • 𝓕 G k):
    0≤(∫ x:Space,⟪T x,B (G x)⟫_ℂ).re :=by
  have hF:=canonical_fft_integrable_from_lap G T hG hGL hT hTL hMult
  have hFG:=actual_hilbert_plancherel G hG hGL
  have hFT:=actual_hilbert_plancherel T hT hTL
  have hBF:Integrable (fun k=>B (𝓕 G k)):=B.integrable_comp hF
  have hBF2:MemLp (fun k=>B (𝓕 G k)) 2 volume:=hFG.1.continuousLinearMap_comp B
  have hInv:=actual_hilbert_fourier_inversion_ae G hG hGL hF
  have hAdj:=actual_fourier_adjoint T (fun k=>B (𝓕 G k)) hT hBF
  have hEq:(∫ x:Space,⟪T x,B (G x)⟫_ℂ)=(∫ k:Space,⟪𝓕 T k,B (𝓕 G k)⟫_ℂ):=by
    rw [←hAdj]
    apply integral_congr_ae
    filter_upwards [hInv] with x hx
    rw [inverse_fourier_commutes_bounded _ _ hF,hx]
  have hProd:MemLp (fun k=>‖𝓕 T k‖*‖B (𝓕 G k)‖) 1 volume:=hBF2.norm.mul' hFT.1.norm
  have hI:Integrable (fun k=>⟪𝓕 T k,B (𝓕 G k)⟫_ℂ):=
    (memLp_one_iff_integrable.mp hProd).mono' (hFT.1.1.inner hBF2.1)
      (ae_of_all _ (fun _=>norm_inner_le_norm _ _))
  rw [hEq,←Complex.reCLM_apply,←Complex.reCLM.integral_comp_comm hI]
  apply integral_nonneg
  intro k
  change 0≤(⟪𝓕 T k,B (𝓕 G k)⟫_ℂ).re
  rw [hMult]
  have hS:0≤lapMultiplier k:=by unfold lapMultiplier;positivity
  change 0≤(⟪(↑(lapMultiplier k):ℂ) • 𝓕 G k,B (𝓕 G k)⟫_ℂ).re
  rw [inner_smul_left]
  simp only [Complex.conj_ofReal,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg hS (hB (𝓕 G k))

/-- The unbounded spectator pairing is obtained using any positive
bounded truncation family converging in the actual L² graph on G.
The existence of this family for a physical self-adjoint A is explicit. -/
theorem positive_spectator_pair_graph (G T AG:Space→H)(B:ℕ→H→L[ℂ] H)
    (hB:∀ n z,0≤(⟪z,B n z⟫_ℂ).re)
    (hG:Integrable G)(hGL:MemLp G 2 volume)(hT:Integrable T)(hTL:MemLp T 2 volume)
    (hAG:MemLp AG 2 volume)
    (hMult:∀ k,𝓕 T k=lapMultiplier k • 𝓕 G k)
    (hApprox:Tendsto (fun n=>∫ x:Space,‖B n (G x)-AG x‖^2) atTop (𝓝 0)):
    0≤(∫ x:Space,⟪T x,AG x⟫_ℂ).re :=by
  have hBL:∀ n,MemLp (fun x=>B n (G x)) 2 volume:=fun n=>hGL.continuousLinearMap_comp (B n)
  let a:=hAG.toLp AG
  let t:=hTL.toLp T
  let b:ℕ→Lp H 2 volume:=fun n=>(hBL n).toLp _
  have hNorm:∀ n,‖b n-a‖^2=∫ x:Space,‖B n (G x)-AG x‖^2:=by
    intro n
    dsimp [b,a]
    rw [←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  have hL:Tendsto b atTop (𝓝 a):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht:Tendsto (fun n=>Real.sqrt (∫ x:Space,‖B n (G x)-AG x‖^2)) atTop (𝓝 0):=by
      have hh:=(Real.continuous_sqrt.continuousAt).tendsto.comp hApprox
      simpa using hh
    refine ht.congr ?_
    intro n
    rw [←hNorm,Real.sqrt_sq (norm_nonneg _)]
  have hPair:Tendsto (fun n=>(⟪t,b n⟫_ℂ).re) atTop (𝓝 (⟪t,a⟫_ℂ).re):=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hL)
  have hPos:∀ n,0≤(⟪t,b n⟫_ℂ).re:=by
    intro n
    dsimp [t,b]
    rw [l2_inner_physical]
    exact positive_bounded_spectator_pair G T (B n) (hB n) hG hGL hT hTL hMult
  have hh:=le_of_tendsto_of_tendsto' tendsto_const_nhds hPair hPos
  simpa [a,t,l2_inner_physical] using hh

end
end ScottFourier
#print axioms ScottFourier.positive_bounded_spectator_pair
#print axioms ScottFourier.positive_spectator_pair_graph
