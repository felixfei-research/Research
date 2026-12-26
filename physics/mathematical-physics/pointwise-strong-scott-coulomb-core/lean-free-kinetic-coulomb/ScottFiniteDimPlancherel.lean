import ScottFiniteDimFourierCorrelation

namespace ScottKinetic
noncomputable section

open MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology

variable {d:ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def gaussW (c:ℝ)(k:(Space d)):ℝ:=Real.exp (-c⁻¹*‖k‖^2)

def gaussC (c:ℝ)(k:(Space d)):ℂ:=(gaussW c k : ℂ)

theorem gaussC_eq (c:ℝ)(k:(Space d)):
    gaussC c k = Complex.exp (-((c⁻¹:ℝ):ℂ)*‖k‖^2) := by
  unfold gaussC gaussW
  rw [Complex.ofReal_exp]
  push_cast
  rfl

theorem gaussC_integrable {c:ℝ}(hc:0<c):Integrable (gaussC (d:=d) c) := by
  change Integrable (fun k : (Space d)=>gaussC c k)
  simp_rw [gaussC_eq]
  have hb:0<((c⁻¹:ℝ):ℂ).re:=by simpa using inv_pos.mpr hc
  simpa using (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=((c⁻¹:ℝ):ℂ)) hb 0 (0:(Space d)))

theorem gaussW_integrable {c:ℝ}(hc:0<c): Integrable (gaussW (d:=d) c) := by
  have h:= (gaussC_integrable (d:=d) hc).norm
  convert h using 1
  funext k
  change gaussW c k=‖(gaussW c k:ℂ)‖
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤gaussW c k from (Real.exp_pos _).le)]

theorem gauss_fourier {c:ℝ}(hc:0<c)(v:(Space d)) :
    𝓕 (gaussC c) v =
      ((Real.pi*c : ℂ)^(Module.finrank ℝ (Space d)/2:ℂ)*
        Complex.exp (-Real.pi^2*c*‖(0:(Space d))-v‖^2)) := by
  have hb:0<((c⁻¹:ℝ):ℂ).re:=by simpa using inv_pos.mpr hc
  rw [show gaussC c = fun k:(Space d)=> Complex.exp (-((c⁻¹:ℝ):ℂ)*‖k‖^2) from funext (gaussC_eq c)]
  rw [fourierIntegral_gaussian_innerProductSpace hb]
  rw [show ((c⁻¹:ℝ):ℂ)=(↑c:ℂ)⁻¹ by norm_cast]
  simp only [div_inv_eq_mul,zero_sub,norm_neg]
  push_cast
  ring_nf

theorem gaussW_nonneg (c:ℝ)(k:(Space d)):0≤gaussW c k := (Real.exp_pos _).le

theorem canonicalFourier_norm_bound (G:(Space d)→H)(k:(Space d)) :
    ‖𝓕 G k‖≤∫ x:(Space d),‖G x‖ := by
  rw [canonicalFourier_eq]
  exact (norm_integral_le_integral_norm (fun x:(Space d)=>canonicalPhase k x • G x)).trans_eq (by
    congr 1;funext x;rw [norm_smul,canonicalPhase_norm,one_mul])

theorem canonicalFourier_continuous (G:(Space d)→H)(hG:Integrable G) : Continuous (𝓕 G) := by
  unfold Real.fourierIntegral
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hG

theorem gauss_weighted_norm_sq_integrable (G:(Space d)→H)(hG:Integrable G){c:ℝ}(hc:0<c) :
    Integrable (fun k=>gaussW c k*‖𝓕 G k‖^2) := by
  let B:=∫ x:(Space d),‖G x‖
  have hB:0≤B:=integral_nonneg (fun _=>norm_nonneg _)
  have hContinuous : Continuous (fun k=>gaussW c k*‖𝓕 G k‖^2) := by
    apply Continuous.mul _ ((canonicalFourier_continuous G hG).norm.pow 2)
    unfold gaussW
    fun_prop
  apply Integrable.mono' ((gaussW_integrable (d:=d) hc).mul_const (B^2)) hContinuous.aestronglyMeasurable
  filter_upwards [] with k
  rw [Real.norm_of_nonneg (mul_nonneg (gaussW_nonneg _ _) (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (gaussW_nonneg _ _)
  have h:=canonicalFourier_norm_bound G k
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem gaussian_corr_transform_flip (G:(Space d)→H)(hG:Integrable G){c:ℝ}(hc:0<c) :
    (∫ v:(Space d), (𝓕 (gaussC c) v) • corr G v) =
      (↑(∫ k:(Space d),gaussW c k*‖𝓕 G k‖^2):ℂ) := by
  have hEq:
      (∫ v:(Space d), (𝓕 (gaussC c) v) • corr G v)=∫ k:(Space d),gaussC c k • (𝓕 (corr G) k) := by
    simpa [Real.fourierIntegral] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner (gaussC_integrable (d:=d) hc) (corr_integrable hG))
  rw [hEq]
  calc
    _ = ∫ k:(Space d), (↑(gaussW c k*‖𝓕 G k‖^2):ℂ) := by
      congr 1
      funext k
      rw [actual_corr_fourier G hG k]
      unfold gaussC
      push_cast
      simp [smul_eq_mul]
    _ = _ := integral_ofReal

theorem actual_gaussian_parseval_tendsto (G:(Space d)→H)(hG:Integrable G)(hL:MemLp G 2 volume):
    Tendsto (fun c:ℝ=>∫ k:(Space d),gaussW c k*‖𝓕 G k‖^2)
      atTop (𝓝 (∫ x:(Space d),‖G x‖^2)) := by
  have hT:= Real.tendsto_integral_gaussian_smul' (corr_integrable hG) (v:=(0:(Space d)))
    (corr_continuous G hL).continuousAt
  have H : Tendsto (fun c:ℝ=> (↑(∫ k:(Space d),gaussW c k*‖𝓕 G k‖^2):ℂ))
      atTop (𝓝 (corr G 0)) := by
    refine hT.congr' ?_
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
    rw [←gaussian_corr_transform_flip G hG hc]
    congr 1
    funext v
    rw [gauss_fourier hc]
  rw [corr_zero] at H
  simpa using (Complex.continuous_re.tendsto _).comp H

def seqW (n:ℕ)(k:(Space d)):ℝ:=gaussW ((n:ℝ)+1) k

theorem seqW_mono (k:(Space d)): Monotone (fun n=>seqW n k) := by
  intro n m hnm
  unfold seqW gaussW
  apply Real.exp_le_exp.mpr
  have H:((m:ℝ)+1)⁻¹≤((n:ℝ)+1)⁻¹:=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  exact mul_le_mul_of_nonneg_right (neg_le_neg H) (sq_nonneg _)

theorem seqW_tendsto (k:(Space d)): Tendsto (fun n=>seqW n k) atTop (𝓝 1) := by
  unfold seqW gaussW
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi:=tendsto_inv_atTop_zero.comp hN
  simpa using Real.continuous_exp.continuousAt.tendsto.comp (hi.neg.mul_const (‖k‖^2))

/-- Actual Hilbert-valued Euclidean Plancherel on L¹∩L². This proves that
the true Fourier integral belongs to L² and its L² energy equals the
physical one, without assuming the Plancherel theorem. Uses correlation,
Gaussian cutoff and monotone convergence; valid in every finite Euclidean dimension. -/
theorem actual_hilbert_plancherel (G:(Space d)→H)(hG:Integrable G)(hL:MemLp G 2 volume):
    MemLp (𝓕 G) 2 volume ∧
      (∫ k:(Space d),‖𝓕 G k‖^2)=(∫ x:(Space d),‖G x‖^2) := by
  let f:ℕ→(Space d)→ℝ:=fun n k=>seqW n k*‖𝓕 G k‖^2
  let g:(Space d)→ℝ:=fun k=>‖𝓕 G k‖^2
  let M:ℝ:=∫ x:(Space d),‖G x‖^2
  have hfi:∀ n,Integrable (f n):=fun n=>gauss_weighted_norm_sq_integrable G hG (by positivity)
  have hfn:∀ n k,0≤f n k:=fun n k=>mul_nonneg (gaussW_nonneg _ _) (sq_nonneg _)
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT:Tendsto (fun n=>∫ k,f n k) atTop (𝓝 M):=
    (actual_gaussian_parseval_tendsto G hG hL).comp hN
  have hT' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
  have hLin : Tendsto (fun n=>∫⁻ k,ENNReal.ofReal (f n k)) atTop (𝓝 (ENNReal.ofReal M)) := by
    simp_rw [←ofReal_integral_eq_lintegral_ofReal (hfi _) (ae_of_all _ (hfn _))]
    exact hT'
  have hMono : ∀ᵐ k ∂(volume:Measure (Space d)), Monotone (fun n=>ENNReal.ofReal (f n k)) := by
    filter_upwards [] with k n m hnm
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (seqW_mono k hnm) (sq_nonneg _))
  have hPoint : ∀ᵐ k ∂(volume:Measure (Space d)),
      Tendsto (fun n=>ENNReal.ofReal (f n k)) atTop (𝓝 (ENNReal.ofReal (g k))) := by
    filter_upwards [] with k
    simpa only [f,g,one_mul,Function.comp_apply] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((seqW_tendsto k).mul_const (‖𝓕 G k‖^2))
  have hLin' := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hfi n).aemeasurable.ennreal_ofReal) hMono hPoint
  have hKey : (∫⁻ k,ENNReal.ofReal (g k))=ENNReal.ofReal M :=
    tendsto_nhds_unique hLin' hLin
  have hCont:Continuous g:=(canonicalFourier_continuous G hG).norm.pow 2
  have hInt:Integrable g:=⟨hCont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun k=>sq_nonneg ‖𝓕 G k‖))).mpr (hKey ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm (canonicalFourier_continuous G hG).aestronglyMeasurable).mpr hInt,?_⟩
  have hEq : (∫ k,g k)=M:=by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun k=>sq_nonneg ‖𝓕 G k‖)) hInt.1,hKey,
      ENNReal.toReal_ofReal (integral_nonneg (fun k=>sq_nonneg ‖G k‖))]
  exact hEq

end
end ScottKinetic
#print axioms ScottKinetic.actual_gaussian_parseval_tendsto
#print axioms ScottKinetic.actual_hilbert_plancherel
