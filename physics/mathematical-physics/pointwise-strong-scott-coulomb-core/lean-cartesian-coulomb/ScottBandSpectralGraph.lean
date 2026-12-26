import ScottSpectralDerivativeRows

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1000000

def spectralBand (n:ℕ):Set (Space d):=closedBall 0 ((n:ℝ)+1)
def spectralCut (f:Space d→H)(n:ℕ):Space d→H:=(spectralBand n).indicator f

theorem spectral_cut_memLp (f:Space d→H)(h:MemLp f 2 volume)(n:ℕ):
    MemLp (spectralCut f n) 2 volume:=h.indicator measurableSet_closedBall

theorem spectral_band_exhausts (k:Space d):∀ᶠ n:ℕ in atTop,k∈spectralBand n:=by
  have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop ‖k‖] with n hn
  simpa [spectralBand,mem_closedBall,dist_zero_right] using hn

theorem spectral_cut_l2 (f:Space d→H)(h:MemLp f 2 volume):
    Tendsto (fun n=>(spectral_cut_memLp f h n).toLp (spectralCut f n)) atTop (𝓝 (h.toLp f)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g:=fun n k=>‖spectralCut f n k-f k‖^2
  have hg (n:ℕ):AEStronglyMeasurable (g n) volume:=((spectral_cut_memLp f h n).1.sub h.1).norm.pow 2
  have hbound (n:ℕ):∀ᵐ k ∂volume,‖g n k‖≤‖f k‖^2:=by
    filter_upwards [] with k
    by_cases hk:k∈spectralBand n <;> simp [g,spectralCut,hk,Real.norm_of_nonneg (sq_nonneg _)]
  have hpoint:∀ᵐ k ∂volume,Tendsto (fun n=>g n k) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [] with k
    apply tendsto_const_nhds.congr'
    filter_upwards [spectral_band_exhausts k] with n hn
    simp [g,spectralCut,hn]
  have hI:Integrable (fun k=>‖f k‖^2) volume:=(memLp_two_iff_integrable_sq_norm h.1).mp h
  have hD:=tendsto_integral_of_dominated_convergence (fun k=>‖f k‖^2) hg hI hbound hpoint
  simp only [integral_zero] at hD
  have hSq:Tendsto (fun n=>‖(spectral_cut_memLp f h n).toLp (spectralCut f n)-h.toLp f‖^2) atTop (𝓝 0):=by
    apply hD.congr
    intro n
    rw [←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hSq

theorem finite_support_l2_integrable (f:Space d→H)(B:Set (Space d))(hB:MeasurableSet B)
    (hV:volume B≠∞)(hL:MemLp f 2 volume)(hSupp:∀ᵐ k ∂volume,k∉B→f k=0):
    Integrable f:=by
  let b:Space d→ℝ:=B.indicator (fun _=>1)
  have hb:MemLp b 2 volume:=memLp_indicator_const 2 hB 1 (Or.inr hV)
  have hprod:MemLp (fun x=>‖f x‖*b x) 1 volume:=hb.mul' hL.norm
  have hInt:=memLp_one_iff_integrable.mp hprod
  have he:(fun k=>‖f k‖*b k)=ᵐ[volume](fun k=>‖f k‖):=by
    filter_upwards [hSupp] with k hk
    by_cases hh:k∈B
    · simp [b,hh]
    · simp [b,hh,hk hh]
  exact (integrable_norm_iff hL.1).mp (hInt.congr he)

theorem spectral_cut_integrable (f:Space d→H)(h:MemLp f 2 volume)(n:ℕ):
    Integrable (spectralCut f n):=
  finite_support_l2_integrable _ _ measurableSet_closedBall measure_closedBall_lt_top.ne
    (spectral_cut_memLp f h n) (ae_of_all _ (fun k hk=>indicator_of_notMem hk f))

-- A band-limited L² function has every polynomial norm moment in L¹.
theorem spectral_cut_moments (f:Space d→H)(h:MemLp f 2 volume)(n m:ℕ):
    Integrable (fun k=>‖k‖^m*‖spectralCut f n k‖):=by
  have hI:=spectral_cut_integrable f h n
  apply (hI.norm.const_mul (((n:ℝ)+1)^m)).mono'
    ((continuous_norm.pow m).aestronglyMeasurable.mul hI.norm.1)
  filter_upwards [] with k
  change ‖‖k‖^m*‖spectralCut f n k‖‖≤((n:ℝ)+1)^m*‖spectralCut f n k‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) m) (norm_nonneg (spectralCut f n k)))]
  by_cases hk:k∈spectralBand n
  · have hK:‖k‖≤(n:ℝ)+1:=by simpa [spectralBand,mem_closedBall,dist_zero_right] using hk
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hK m) (norm_nonneg _)
  · simp [spectralCut,hk]

-- The constructed unitary inverse agrees with the genuine inverse integral
-- on every integrable L² frequency input.
theorem unitary_inverse_integrable (f:Space d→H)(hi:Integrable f)(hL:MemLp f 2 volume):
    actualFourierUnitary.symm (hL.toLp f) =
      (inverse_hilbert_plancherel f hi hL).1.toLp (𝓕⁻ f):=by
  let U:=actualFourierUnitary (d:=d) (H:=H)
  let v:L:=hL.toLp f
  have hv:Integrable (v:(Space d)→H):=hi.congr hL.coeFn_toLp.symm
  let a:l1l2Domain (d:=d) (H:=H):=⟨v,hv⟩
  have ha:fullFourierCLM.adjoint v=(inverse_hilbert_plancherel (a:L) a.prop (Lp.memLp _)).1.toLp (𝓕⁻ (a:L)):=
    full_fourier_adjoint_on_dense a
  have hU:(U:L→L[ℂ] L)=fullFourierCLM:=rfl
  have hAdj:fullFourierCLM.adjoint=(U.symm : L→L[ℂ] L):=by rw [←hU];exact LinearIsometryEquiv.adjoint_eq_symm U
  rw [hAdj] at ha
  change U.symm v=_ at ha
  change U.symm v=_
  rw [ha]
  apply MemLp.toLp_congr
  apply ae_of_all
  intro k
  rw [actual_inverse_phase,actual_inverse_phase]
  apply integral_congr_ae
  filter_upwards [hL.coeFn_toLp] with x hx
  change (starRingEnd ℂ) (canonicalPhase x k) • v x=(starRingEnd ℂ) (canonicalPhase x k) • f x
  rw [hx]

end
end ScottKinetic
#print axioms ScottKinetic.spectral_cut_l2
#print axioms ScottKinetic.spectral_cut_moments
#print axioms ScottKinetic.unitary_inverse_integrable
