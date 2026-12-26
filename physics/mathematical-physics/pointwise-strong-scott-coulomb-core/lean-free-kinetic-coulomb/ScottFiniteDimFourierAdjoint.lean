import ScottFiniteDimPlancherel

namespace ScottKinetic
noncomputable section

open MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology

variable {d:ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inverse_hilbert_plancherel (G:(Space d)→H)(hG:Integrable G)(hL:MemLp G 2 volume):
    MemLp (𝓕⁻ G) 2 volume ∧
      (∫ k:(Space d),‖𝓕⁻ G k‖^2)=(∫ x:(Space d),‖G x‖^2) := by
  have h:=actual_hilbert_plancherel G hG hL
  have ht:𝓕⁻ G=(fun k=>𝓕 G (-k)):=by funext k;rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  rw [ht]
  refine ⟨h.1.comp_measurePreserving (Measure.measurePreserving_neg _),?_⟩
  rw [integral_neg_eq_self (f:=fun k=>‖𝓕 G k‖^2)]
  exact h.2

theorem canonicalPhase_conj_inv (k x:(Space d)) :
    (starRingEnd ℂ) (canonicalPhase k x)=Complex.exp ((↑(2*Real.pi*⟪k,x⟫_ℝ):ℂ)*I) := by
  unfold canonicalPhase
  rw [←Complex.exp_conj]
  congr 1
  rw [real_inner_comm k x]
  simp [map_mul,Complex.conj_I]
  push_cast
  rw [map_ofNat]
  ring <;> simp

theorem actual_inverse_phase (A:(Space d)→H)(x:(Space d)) :
    𝓕⁻ A x=∫ k:(Space d),(starRingEnd ℂ) (canonicalPhase k x) • A k := by
  rw [Real.fourierIntegralInv_eq']
  congr 1
  funext k
  rw [canonicalPhase_conj_inv]

theorem inverse_phase_integrable (A:(Space d)→H)(hA:Integrable A)(x:(Space d)):
    Integrable (fun k=>(starRingEnd ℂ) (canonicalPhase k x) • A k) := by
  have hC : Continuous (fun k=>(starRingEnd ℂ) (canonicalPhase k x)) := by
    unfold canonicalPhase
    fun_prop
  apply Integrable.mono' hA.norm (hC.aestronglyMeasurable.smul hA.1)
  filter_upwards [] with k
  rw [norm_smul,Complex.norm_conj,canonicalPhase_norm,one_mul]

theorem adjoint_pair_integrable (G A:(Space d)→H)(hG:Integrable G)(hA:Integrable A):
    Integrable (fun p:(Space d)×(Space d)=>⟪canonicalPhase p.2 p.1 • G p.1,A p.2⟫_ℂ) (volume.prod volume) := by
  have hC:Continuous (fun p:(Space d)×(Space d)=>canonicalPhase p.2 p.1):=by
    unfold canonicalPhase
    fun_prop
  apply Integrable.mono' (hG.norm.mul_prod hA.norm)
    ((hC.aestronglyMeasurable.smul hG.1.comp_fst).inner hA.1.comp_snd)
  filter_upwards [] with p
  exact (norm_inner_le_norm _ _).trans (by rw [norm_smul,canonicalPhase_norm,one_mul])

/-- Exact Hilbert adjoint relation on L¹ data in physical and frequency
variables, with the actual inverse Fourier integral. -/
theorem actual_fourier_adjoint (G A:(Space d)→H)(hG:Integrable G)(hA:Integrable A):
    (∫ x:(Space d),⟪G x,𝓕⁻ A x⟫_ℂ) = ∫ k:(Space d),⟪𝓕 G k,A k⟫_ℂ := by
  calc
    _=∫ x:(Space d),∫ k:(Space d),⟪G x,(starRingEnd ℂ) (canonicalPhase k x) • A k⟫_ℂ := by
      congr 1
      funext x
      rw [actual_inverse_phase,integral_inner (inverse_phase_integrable A hA x)]
    _=∫ x:(Space d),∫ k:(Space d),⟪canonicalPhase k x • G x,A k⟫_ℂ := by
      congr 1
      funext x
      congr 1
      funext k
      rw [inner_smul_left,inner_smul_right]
    _=∫ k:(Space d),∫ x:(Space d),⟪canonicalPhase k x • G x,A k⟫_ℂ :=
      integral_integral_swap (adjoint_pair_integrable G A hG hA)
    _=∫ k:(Space d),⟪𝓕 G k,A k⟫_ℂ := by
      congr 1
      funext k
      rw [inner_integral_left (phase_density_integrable G hG k),canonicalFourier_eq]

theorem l2_inner_physical (G J:(Space d)→H)(hG:MemLp G 2 volume)(hJ:MemLp J 2 volume):
    ⟪hG.toLp G,hJ.toLp J⟫_ℂ=∫ x:(Space d),⟪G x,J x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp,hJ.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem l2_norm_sq_physical (G:(Space d)→H)(hG:MemLp G 2 volume):
    ‖hG.toLp G‖^2=∫ x:(Space d),‖G x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),l2_inner_physical]
  have hI : (∫ x:(Space d),⟪G x,G x⟫_ℂ)=(↑(∫ x:(Space d),‖G x‖^2):ℂ) := by
    calc
      _=∫ x:(Space d),(↑(‖G x‖^2):ℂ) := by
        congr 1
        funext x
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      _=_ := integral_ofReal
  rw [hI]
  change Complex.re (↑(∫ x:(Space d),‖G x‖^2):ℂ)=_
  simp

/-- For a physical Hilbert L¹∩L² function with integrable true Fourier
transform, the inverse Fourier integral is equal almost everywhere to
the physical function. This derives L² inversion using actual proved
Plancherel and the adjoint relation, without assuming any continuity
of the original physical function. -/
theorem actual_hilbert_fourier_inversion_ae (G:(Space d)→H)(hG:Integrable G)
    (hL:MemLp G 2 volume)(hF:Integrable (𝓕 G)):
    (𝓕⁻ (𝓕 G))=ᵐ[volume] G := by
  have h1:=actual_hilbert_plancherel G hG hL
  have h2:=inverse_hilbert_plancherel (𝓕 G) hF h1.1
  let S:=𝓕⁻ (𝓕 G)
  let g:=hL.toLp G
  let s:=h2.1.toLp S
  have hg2:‖g‖^2=∫ x:(Space d),‖G x‖^2:=l2_norm_sq_physical G hL
  have hs2:‖s‖^2=∫ x:(Space d),‖G x‖^2:= (l2_norm_sq_physical S h2.1).trans (h2.2.trans h1.2)
  have hc:⟪g,s⟫_ℂ=(↑(∫ x:(Space d),‖G x‖^2):ℂ) := by
    unfold g s S
    rw [l2_inner_physical,actual_fourier_adjoint G (𝓕 G) hG hF,←h1.2]
    calc
      _=∫ k:(Space d),(↑(‖𝓕 G k‖^2):ℂ):=by
        congr 1
        funext k
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      _=_:=integral_ofReal
  have hzero:‖g-s‖^2=0:=by
    rw [norm_sub_sq (𝕜:=ℂ),hg2,hs2,hc]
    change (∫ x:(Space d),‖G x‖^2)-2*Complex.re (↑(∫ x:(Space d),‖G x‖^2):ℂ)+(∫ x:(Space d),‖G x‖^2)=0
    simp
    ring
  have he:g=s:= by
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hRepG:=hL.coeFn_toLp
  have hRepS:=h2.1.coeFn_toLp
  filter_upwards [hRepG,hRepS] with x hx hy
  change S x=G x
  change s x=S x at hy
  change g x=G x at hx
  exact hy.symm.trans ((congrArg (fun q: Lp H 2 (volume:Measure (Space d))=>q x) he.symm).trans hx)

end
end ScottKinetic
#print axioms ScottKinetic.inverse_hilbert_plancherel
#print axioms ScottKinetic.actual_fourier_adjoint
#print axioms ScottKinetic.actual_hilbert_fourier_inversion_ae
