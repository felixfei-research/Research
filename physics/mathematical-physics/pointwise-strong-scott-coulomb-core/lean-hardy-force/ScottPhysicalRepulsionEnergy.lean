import ScottActualCoulombRepulsionLimit

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

/-- Genuine slice identity for the real part of the tag Hilbert pairing.
The a.e. representative equalities are physical input identities, not a
pairing sign assumption. Fubini transfers the actually proved product pairing. -/
theorem actual_tag_slice_real_pair (Wp Tp:Ω×Space→V)
    (W T:Space→Lp V 2 μ)
    (hWp:MemLp Wp 2 (μ.prod volume)) (hTp:MemLp Tp 2 (μ.prod volume))
    (hW:MemLp W 2 volume) (hT:MemLp T 2 volume)
    (hWrep:∀ᵐ x ∂volume, ∀ᵐ y ∂μ, W x y=Wp (y,x))
    (hTrep:∀ᵐ x ∂volume, ∀ᵐ y ∂μ, T x y=Tp (y,x)) :
    (∫ x:Space,⟪W x,T x⟫_ℂ).re=∫ z:Ω×Space,⟪Wp z,Tp z⟫_ℝ ∂μ.prod volume :=by
  have hProd:MemLp (fun x:Space=>‖W x‖*‖T x‖) 1 volume:=hT.norm.mul' hW.norm
  have hI:Integrable (fun x:Space=>⟪W x,T x⟫_ℂ):=
    (memLp_one_iff_integrable.mp hProd).mono' (hW.1.inner hT.1)
      (ae_of_all _ (fun _=>norm_inner_le_norm _ _))
  rw [←Complex.reCLM_apply,←Complex.reCLM.integral_comp_comm hI,
    integral_prod_symm _ (actual_l2_real_pair_integrable hWp hTp)]
  apply integral_congr_ae
  filter_upwards [hWrep,hTrep] with x hx hy
  have hloc:=L2.integrable_inner (𝕜:=ℂ) (W x) (T x)
  rw [L2.inner_def,←Complex.reCLM.integral_comp_comm hloc]
  apply integral_congr_ae
  filter_upwards [hx,hy] with y hz ht
  rw [hz,ht]
  rfl

theorem actual_tagged_l2_force_bound {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T A W F:Space→H)
    (hT:MemLp T 2 volume)(hA:MemLp A 2 volume)(hW:MemLp W 2 volume)(hF:MemLp F 2 volume)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=F x)
    (hApos:0≤(∫ x:Space,⟪T x,A x⟫_ℂ).re)
    (hWpos:0≤(∫ x:Space,⟪T x,W x⟫_ℂ).re) :
    (∫ x:Space,‖T x‖^2)≤∫ x:Space,‖F x‖^2 :=by
  let t:=hT.toLp T
  let a:=hA.toLp A
  let w:=hW.toLp W
  let f:=hF.toLp F
  have he:t+a+w=f:=by
    dsimp [t,a,w,f]
    rw [←MemLp.toLp_add,←MemLp.toLp_add]
    exact ((hT.add hA).add hW).toLp_congr hF hEq
  have ha:0≤(⟪t,a⟫_ℂ).re:=by
    dsimp [t,a]
    rw [l2_inner_physical]
    exact hApos
  have hw:0≤(⟪t,w⟫_ℂ).re:=by
    dsimp [t,w]
    rw [l2_inner_physical]
    exact hWpos
  have hp:=congrArg (fun z=> (⟪t,z⟫_ℂ).re) he
  simp only [inner_add_right,Complex.add_re] at hp
  have hnormEq : (⟪t,t⟫_ℂ).re=‖t‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) t).symm
  rw [hnormEq] at hp
  have hcs : (⟪t,f⟫_ℂ).re ≤ ‖t‖ * ‖f‖ := re_inner_le_norm (𝕜:=ℂ) t f
  have hnorm:‖t‖≤‖f‖:=by
    by_contra! hh
    have hk:=mul_pos (sub_pos.mpr hh) (show 0<‖t‖ by linarith [norm_nonneg f])
    nlinarith only [hp,ha,hw,hcs,hk]
  have hsq:=pow_le_pow_left₀ (norm_nonneg t) hnorm 2
  simpa only [t,f,l2_norm_sq_physical] using hsq

variable {ι:Type*} [Fintype ι]

/-- Estimate the actual tag Laplacian from the force with both nonnegative
terms derived: Fourier spectator graph truncations and singular Coulomb
repulsion obtained by two integrations by parts and strong L² graph limits.
The physical tag/PDE domain and graph approximation hypotheses remain
explicit, as does fixed finite system W G∈L² from physical Hardy. -/
theorem actual_physical_tag_force_energy
    (G T A W F:Space→Lp V 2 μ)
    (hGi:Integrable G)(hGL:MemLp G 2 volume)
    (hTi:Integrable T)(hTL:MemLp T 2 volume)
    (hAL:MemLp A 2 volume)(hWL:MemLp W 2 volume)(hFL:MemLp F 2 volume)
    (seqTag:ℕ→Space→Lp V 2 μ)
    (hCtag:∀ n,ContDiff ℝ 2 (seqTag n))(hStag:∀ n,HasCompactSupport (seqTag n))
    (hErrTag:Tendsto (fun n=>∫ x:Space,‖seqTag n x-G x‖) atTop (𝓝 0))
    (hTErrTag:Tendsto (fun n=>∫ x:Space,‖negLap (seqTag n) x-T x‖) atTop (𝓝 0))
    (B:ℕ→(Lp V 2 μ)→L[ℂ] (Lp V 2 μ)) (hB:∀ n z,0≤(⟪z,B n z⟫_ℂ).re)
    (hApproxA:Tendsto (fun n=>∫ x:Space,‖B n (G x)-A x‖^2) atTop (𝓝 0))
    (Gp Tp:Ω×Space→V)(seq:ℕ→Ω→Space→V)
    (hGp:MemLp Gp 2 (μ.prod volume))(hTp:MemLp Tp 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-Gp z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-Tp z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    {s:ℝ}(hs:0≤s)(c:Ω→ι→Space)(hc:∀ j,Measurable (fun y=>c y j))
    (hWGP:MemLp (fun z=>productSmoothedRepulsion s 0 c z • Gp z) 2 (μ.prod volume))
    (hGrep:∀ᵐ x ∂volume,∀ᵐ y ∂μ,G x y=Gp (y,x))
    (hTrep:∀ᵐ x ∂volume,∀ᵐ y ∂μ,T x y=Tp (y,x))
    (hWrep:∀ᵐ x ∂volume,∀ᵐ y ∂μ,W x y=productSmoothedRepulsion s 0 c (y,x) • G x y)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=F x) :
    (∫ x:Space,‖T x‖^2)≤∫ x:Space,‖F x‖^2 :=by
  have hMult:=actual_weak_fourier_negLap G T seqTag hGi hTi hCtag hStag hErrTag hTErrTag
  have hApos:=positive_spectator_pair_graph G T A B hB hGi hGL hTi hTL hAL hMult hApproxA
  have hWp:=actual_singular_repulsive_pair_graph μ Gp Tp seq hGp hTp hC hSeq hSeqT hErr hTErr hs c hc hWGP
  have hWrep' : ∀ᵐ x ∂volume,∀ᵐ y ∂μ,W x y=productSmoothedRepulsion s 0 c (y,x) • Gp (y,x):=by
    filter_upwards [hWrep,hGrep] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    rw [hy,hy']
  have hWpos' : 0≤(∫ x:Space,⟪W x,T x⟫_ℂ).re:=by
    rw [actual_tag_slice_real_pair μ _ Tp W T hWGP hTp hWL hTL hWrep' hTrep]
    exact hWp
  have hSym:(∫ x:Space,⟪T x,W x⟫_ℂ).re=(∫ x:Space,⟪W x,T x⟫_ℂ).re:=by
    rw [←l2_inner_physical T W hTL hWL,←l2_inner_physical W T hWL hTL]
    exact inner_re_symm (𝕜:=ℂ) (hTL.toLp T) (hWL.toLp W)
  exact actual_tagged_l2_force_bound T A W F hTL hAL hWL hFL hEq hApos (hSym.symm ▸ hWpos')

end
end ScottFourier
#print axioms ScottFourier.actual_tag_slice_real_pair
#print axioms ScottFourier.actual_physical_tag_force_energy
