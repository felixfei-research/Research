import BOActualHardyDerivativeDomain

/-! The actual H¹ weighted-coefficient Hardy domain has a genuine
continuous boundary representative obtained by its absolutely
summable Fourier series. Its L² class is exactly the original state
by actual Hilbert basis expansion. The relative D bound is expressed
in the true Hilbert L² and derivative norms. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_hardy_coefficient_square_summable (f:H):
    Summable (fun n:ℕ=>‖actualHardyCoefficient T f n‖^2) := by
  have h:=((actualHardyHilbertBasis T).repr f).property.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_hardy_repr_coefficient T] using h

theorem actual_hardy_parseval_norm (f:H):
    (∑' n:ℕ,‖actualHardyCoefficient T f n‖^2)=‖f‖^2 := by
  have h:= lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) ((actualHardyHilbertBasis T).repr f)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_hardy_repr_coefficient T,LinearIsometryEquiv.norm_map] using h.symm

theorem actual_Hardy_D_weight_summable (f:D):
    Summable (fun n:ℕ=>((n:ℝ)*‖actualHardyCoefficient T f n‖)^2) := by
  have h:=actual_hardy_coefficient_square_summable T (actualHardyDerivative T f)
  simpa only [actual_hardy_derivative_coefficient T,norm_mul,Complex.norm_natCast] using h

theorem actual_Hardy_D_parseval (f:D):
    (∑' n:ℕ,((n:ℝ)*‖actualHardyCoefficient T f n‖)^2)=‖actualHardyDerivative T f‖^2 := by
  have h:=actual_hardy_parseval_norm T (actualHardyDerivative T f)
  simpa only [actual_hardy_derivative_coefficient T,norm_mul,Complex.norm_natCast] using h

theorem actual_Hardy_domain_coefficient_summable (f:D):
    Summable (fun n:ℕ=>‖actualHardyCoefficient T f n‖) :=
  (actual_fourier_head_tail_estimate (actualHardyCoefficient T f) 0
    (actual_hardy_coefficient_square_summable T f) (actual_Hardy_D_weight_summable T f)).1

theorem actual_Hardy_character_series_norm_summable (f:D):
    Summable (fun n:ℕ=>‖actualHardyCoefficient T f n • (fourier (n:ℤ):C(X,ℂ))‖) := by
  simpa only [norm_smul,fourier_norm,mul_one] using actual_Hardy_domain_coefficient_summable T f

def actualHardyDomainContinuous (f:D):C(X,ℂ):=
    ∑' n:ℕ,actualHardyCoefficient T f n • fourier (n:ℤ)

theorem actual_Hardy_domain_continuous_L2 (f:D):
    ContinuousMap.toLp 2 μ ℂ (actualHardyDomainContinuous T f)=((f:H):L) := by
  let f₀:H:=f
  have hB:HasSum (fun n:ℕ=>actualHardyCoefficient T f₀ n • actualHardyBasis T n) f₀:=by
    simpa only [actual_hardy_repr_coefficient T,actual_hardy_Hilbert_basis_eq T] using
      (actualHardyHilbertBasis T).hasSum_repr f₀
  have hBL:=((actualHardySpace T).subtypeL).hasSum hB
  have hF:Summable (fun n:ℕ=>actualHardyCoefficient T f₀ n • (fourier (n:ℤ):C(X,ℂ))):=
    Summable.of_norm (actual_Hardy_character_series_norm_summable T f)
  have hMap:HasSum (fun n:ℕ=>ContinuousMap.toLp 2 μ ℂ (actualHardyCoefficient T f₀ n • fourier (n:ℤ)))
      (ContinuousMap.toLp 2 μ ℂ (actualHardyDomainContinuous T f)):=
    (ContinuousMap.toLp 2 μ ℂ).hasSum hF.hasSum
  have he:(fun n:ℕ=>ContinuousMap.toLp 2 μ ℂ (actualHardyCoefficient T f₀ n • fourier (n:ℤ)))=
      (fun n:ℕ=>(actualHardySpace T).subtypeL (actualHardyCoefficient T f₀ n • actualHardyBasis T n)):=by
    funext n
    rw [map_smul,map_smul]
    rfl
  rw [he] at hMap
  exact hMap.unique hBL

theorem actual_Hardy_domain_continuous_ae (f:D):
    (fun t=>actualHardyDomainContinuous T f t)=ᵐ[μ] (fun t=>(f:H).1 t) := by
  have h:=ContinuousMap.coeFn_toLp (𝕜:=ℂ) μ (actualHardyDomainContinuous T f) (p:=2)
  rw [actual_Hardy_domain_continuous_L2 T f] at h
  exact h.symm

theorem actual_Hardy_domain_relative_D_estimate (ε:ℝ) (hε:0<ε):
    ∃ C≥0,∀ f:D,‖actualHardyDomainContinuous T f‖≤C*‖(f:H)‖+ε*‖actualHardyDerivative T f‖ := by
  have hT:Tendsto (fun N=>Real.sqrt (actualFourierTailWeight N)) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp actual_fourier_tail_weight_tendsto
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 hT).2 ε hε)
  refine ⟨Real.sqrt (N+1:ℕ),Real.sqrt_nonneg _,fun f=>?_⟩
  have h:= (actual_fourier_head_tail_estimate (actualHardyCoefficient T f) N
    (actual_hardy_coefficient_square_summable T f) (actual_Hardy_D_weight_summable T f)).2
  rw [actual_hardy_parseval_norm T,actual_Hardy_D_parseval T,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  have hS:=actual_Hardy_character_series_norm_summable T f
  calc
    ‖actualHardyDomainContinuous T f‖≤∑' n:ℕ,‖actualHardyCoefficient T f n • (fourier (n:ℤ):C(X,ℂ))‖:=
      norm_tsum_le_tsum_norm hS
    _=∑' n:ℕ,‖actualHardyCoefficient T f n‖:=by simp only [norm_smul,fourier_norm,mul_one]
    _≤_:=h.trans (add_le_add_left (mul_le_mul_of_nonneg_right (hN N le_rfl).le (norm_nonneg _)) _)

#print axioms BOActual.actual_hardy_coefficient_square_summable
#print axioms BOActual.actual_hardy_parseval_norm
#print axioms BOActual.actual_Hardy_D_weight_summable
#print axioms BOActual.actual_Hardy_D_parseval
#print axioms BOActual.actual_Hardy_domain_coefficient_summable
#print axioms BOActual.actual_Hardy_character_series_norm_summable
#print axioms BOActual.actual_Hardy_domain_continuous_L2
#print axioms BOActual.actual_Hardy_domain_continuous_ae
#print axioms BOActual.actual_Hardy_domain_relative_D_estimate
end BOActual
