import ScottSpectralDerivativeRows

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1000000

def compactSmoothL2 (f:Space d→H)(hf:ContDiff ℝ 0 f)(hs:HasCompactSupport f):L:=
  (hf.continuous.memLp_of_hasCompactSupport hs).toLp f

theorem fourier_compact_smooth (f:Space d→H)(hC:ContDiff ℝ 0 f)(hS:HasCompactSupport f):
    actualFourierUnitary (compactSmoothL2 f hC hS)=ᵐ[volume] 𝓕 f:=by
  let g:=compactSmoothL2 f hC hS
  have hm:MemLp f 2 volume:=hC.continuous.memLp_of_hasCompactSupport hS
  have hg:g=ᵐ[volume] f:=hm.coeFn_toLp
  have hi:Integrable f:=hC.continuous.integrable_of_hasCompactSupport hS
  have hgi:Integrable (g:(Space d)→H):=hi.congr hg.symm
  let u:l1l2Domain (d:=d) (H:=H):=⟨g,hgi⟩
  change fullFourierCLM (u:L)=ᵐ[volume] 𝓕 f
  rw [full_fourier_on_dense]
  change (actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).1.toLp (𝓕 (u:L))=ᵐ[volume] _
  apply (MemLp.coeFn_toLp _).trans
  apply ae_of_all
  intro k
  rw [canonicalFourier_eq,canonicalFourier_eq]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  change canonicalPhase k x • g x=canonicalPhase k x • f x
  rw [hx]

theorem smooth_first_derivative_fourier (f:Space d→H)(hC:ContDiff ℝ 2 f)(hS:HasCompactSupport f)
    (i:Fin d):
    actualFourierUnitary (compactSmoothL2 (dirDeriv f (kineticBasis i))
      ((smooth_dirDeriv_contDiff f hC _).of_le (by norm_num)) (smooth_dirDeriv_support _ hS _))=ᵐ[volume]
      (fun k=>derivativeWeight i k • 𝓕 f k):=by
  apply (fourier_compact_smooth _ _ _).trans
  apply ae_of_all
  intro k
  unfold derivativeWeight
  exact fourier_dirDeriv f _ (hC.continuous.integrable_of_hasCompactSupport hS)
    (hC.differentiable (by norm_num))
    ((hC.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hS.fderiv ℝ)) k

theorem derivative_weight_conj (i:Fin d)(k:Space d):
    (starRingEnd ℂ) (derivativeWeight i k)= -derivativeWeight i k:=by
  unfold derivativeWeight derivMultiplier
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
  ring

/-- Weak derivative tested against every compact smooth Hilbert-valued
test. Derived from the actual Fourier identity on test functions and
the constructed L² unitary. -/
theorem spectral_first_weak_pairing (u:(actualFreeKinetic (d:=d) (H:=H)).domain)
    (i:Fin d)(f:Space d→H)(hC:ContDiff ℝ 2 f)(hS:HasCompactSupport f):
    ⟪compactSmoothL2 f (hC.of_le (by norm_num)) hS,spectralFirstDerivative u i⟫_ℂ=
      -⟪compactSmoothL2 (dirDeriv f (kineticBasis i))
        ((smooth_dirDeriv_contDiff f hC _).of_le (by norm_num)) (smooth_dirDeriv_support _ hS _),(u:L)⟫_ℂ:=by
  let p:=compactSmoothL2 f (hC.of_le (by norm_num)) hS
  let q:=compactSmoothL2 (dirDeriv f (kineticBasis i))
      ((smooth_dirDeriv_contDiff f hC _).of_le (by norm_num)) (smooth_dirDeriv_support _ hS _)
  let F:=actualFourierUnitary (d:=d) (H:=H)
  change ⟪p,spectralFirstDerivative u i⟫_ℂ= -⟪q,(u:L)⟫_ℂ
  rw [←F.inner_map_map p _,←F.inner_map_map q _,L2.inner_def,L2.inner_def,←integral_neg]
  apply integral_congr_ae
  filter_upwards [fourier_compact_smooth f (hC.of_le (by norm_num)) hS,
    spectral_first_derivative_fourier u i,smooth_first_derivative_fourier f hC hS i] with k hp hd hq
  change F p k=𝓕 f k at hp
  change F (spectralFirstDerivative u i) k=derivativeWeight i k • F (u:L) k at hd
  change F q k=derivativeWeight i k • 𝓕 f k at hq
  rw [hp,hd,hq,inner_smul_right,inner_smul_left,derivative_weight_conj,neg_mul,neg_neg]

/-- Every mixed second spectral derivative is the genuine second weak
derivative of the first row, again against compact smooth tests. -/
theorem spectral_second_weak_pairing (u:(actualFreeKinetic (d:=d) (H:=H)).domain)
    (i j:Fin d)(f:Space d→H)(hC:ContDiff ℝ 2 f)(hS:HasCompactSupport f):
    ⟪compactSmoothL2 f (hC.of_le (by norm_num)) hS,spectralSecondDerivative u i j⟫_ℂ=
      -⟪compactSmoothL2 (dirDeriv f (kineticBasis i))
        ((smooth_dirDeriv_contDiff f hC _).of_le (by norm_num)) (smooth_dirDeriv_support _ hS _),
        spectralFirstDerivative u j⟫_ℂ:=by
  let p:=compactSmoothL2 f (hC.of_le (by norm_num)) hS
  let q:=compactSmoothL2 (dirDeriv f (kineticBasis i))
      ((smooth_dirDeriv_contDiff f hC _).of_le (by norm_num)) (smooth_dirDeriv_support _ hS _)
  let F:=actualFourierUnitary (d:=d) (H:=H)
  change ⟪p,spectralSecondDerivative u i j⟫_ℂ= -⟪q,spectralFirstDerivative u j⟫_ℂ
  rw [←F.inner_map_map p _,←F.inner_map_map q _,L2.inner_def,L2.inner_def,←integral_neg]
  apply integral_congr_ae
  filter_upwards [fourier_compact_smooth f (hC.of_le (by norm_num)) hS,
    spectral_second_derivative_fourier u i j,smooth_first_derivative_fourier f hC hS i,
    spectral_first_derivative_fourier u j] with k hp hd hq hj
  change F p k=𝓕 f k at hp
  change F (spectralSecondDerivative u i j) k=(derivativeWeight i k*derivativeWeight j k) • F (u:L) k at hd
  change F q k=derivativeWeight i k • 𝓕 f k at hq
  change F (spectralFirstDerivative u j) k=derivativeWeight j k • F (u:L) k at hj
  rw [hp,hd,hq,hj,inner_smul_right,inner_smul_left,inner_smul_right,derivative_weight_conj,neg_mul,neg_neg]
  ring

end
end ScottKinetic
#print axioms ScottKinetic.spectral_first_weak_pairing
#print axioms ScottKinetic.spectral_second_weak_pairing
