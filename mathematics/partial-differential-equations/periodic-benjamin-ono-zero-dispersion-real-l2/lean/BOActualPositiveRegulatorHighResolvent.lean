import BOActualHardyToeplitzOperator

/-! Genuine positive-dispersion unbounded Toeplitz regulator on the
actual weighted Hardy domain. The arbitrarily small relative bound
and explicit dD resolvent give a real Neumann-series inverse at
sufficiently large positive or negative imaginary spectral parameter.
No blanket Kato–Rellich assertion is used in this construction. -/
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualHardyPositiveRegulator (d:ℝ) (φ:L):D→ₗ[ℂ]H:=
  (d:ℂ) • actualHardyDerivative T + actualHardyToeplitz T φ

theorem actual_Hardy_positive_regulator_symmetric (d:ℝ) (φ:L)
    (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (f g:D):
    inner ℂ (actualHardyPositiveRegulator T d φ f) (g:H)=inner ℂ (f:H) (actualHardyPositiveRegulator T d φ g) := by
  unfold actualHardyPositiveRegulator
  simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,actual_hardy_derivative_symmetry T,actual_Hardy_Toeplitz_real_symmetry T φ hφ]

def actualHardyDResolventToDomain (d:ℝ) (hd:0<d) (z:ℂ) (hz:z.im≠0):H→ₗ[ℂ]D:=
  (actualScaledDResolvent T d z hz).toLinearMap.codRestrict D (actual_scaled_D_resolvent_domain T d hd z hz)

def actualHardyHighResolventPerturbationLinear (d:ℝ) (hd:0<d) (φ:L) (Y:ℝ) (hY:Y≠0):H→ₗ[ℂ]H:=
  (actualHardyToeplitz T φ).comp
    (actualHardyDResolventToDomain T d hd ((Y:ℂ)*I) (by simpa using hY))

theorem actual_Hardy_high_perturbation_linear_bound (d:ℝ) (hd:0<d) (φ:L)
    (C:ℝ) (hC:0≤C)
    (hRel:∀ f:D,‖actualHardyToeplitz T φ f‖≤C*‖(f:H)‖+(d/4)*‖actualHardyDerivative T f‖)
    (Y:ℝ) (hY:Y≠0) (hYbig:4*C≤|Y|) (f:H):
    ‖actualHardyHighResolventPerturbationLinear T d hd φ Y hY f‖≤(1/2:ℝ)*‖f‖ := by
  let z:ℂ:=(Y:ℂ)*I
  have hz:z.im≠0:=by simpa [z] using hY
  let R:=actualScaledDResolvent T d z hz
  let g:=actualHardyDResolventToDomain T d hd z hz f
  have hRg:‖(g:H)‖≤(1/|Y|)*‖f‖:=by
    change ‖R f‖≤_
    exact (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (by simpa [R,z] using actual_scaled_D_resolvent_opNorm T d z hz) (norm_nonneg _))
  have hDg:‖actualHardyDerivative T g‖≤(1/d)*‖f‖:=
    actual_scaled_D_imag_resolvent_derivative_norm T d Y hd hY f
  have hCY:C/|Y|≤1/4:=by
    apply (div_le_iff₀ (abs_pos.mpr hY)).mpr
    linarith only [hYbig]
  have he:(d/4)*(1/d)=(1/4:ℝ):=by field_simp [hd.ne']
  change ‖actualHardyToeplitz T φ g‖≤_
  calc
    _≤C*‖(g:H)‖+(d/4)*‖actualHardyDerivative T g‖:=hRel g
    _≤C*((1/|Y|)*‖f‖)+(d/4)*((1/d)*‖f‖):=
      add_le_add (mul_le_mul_of_nonneg_left hRg hC) (mul_le_mul_of_nonneg_left hDg (by positivity))
    _=(C/|Y|)*‖f‖+(1/4:ℝ)*‖f‖:=by rw [←mul_assoc,←mul_assoc,he];ring
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hCY (norm_nonneg f)]

theorem actual_Hardy_positive_regulator_high_resolvent_exists (d:ℝ) (hd:0<d) (φ:L):
    ∃ C≥0,∀ Y:ℝ,Y≠0→4*C≤|Y|→
      ∃ R:H→L[ℂ]H,∃ rdom:∀ x,R x∈D,
        (∀ x,actualHardyPositiveRegulator T d φ ⟨R x,rdom x⟩-((Y:ℂ)*I) • R x=x) ∧
        ∀ f:D,R (actualHardyPositiveRegulator T d φ f-((Y:ℂ)*I) • (f:H))=f := by
  obtain ⟨C,hC,hRel⟩:=actual_Hardy_Toeplitz_relative_D T φ (d/4) (by positivity)
  refine ⟨C,hC,?_⟩
  intro Y hY hYbig
  let z:ℂ:=(Y:ℂ)*I
  have hz:z.im≠0:=by simpa [z] using hY
  let R0:=actualScaledDResolvent T d z hz
  let K:= (actualHardyHighResolventPerturbationLinear T d hd φ Y hY).mkContinuous (1/2)
    (actual_Hardy_high_perturbation_linear_bound T d hd φ C hC hRel Y hY hYbig)
  have hK:‖K‖≤1/2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (actual_Hardy_high_perturbation_linear_bound T d hd φ C hC hRel Y hY hYbig)
  let W:H→L[ℂ]H :=1+K
  have hW:IsUnit W:=by
    change IsUnit (1+K)
    rw [←sub_neg_eq_add]
    have hn:‖(-K:H→L[ℂ]H)‖<1:= (norm_neg K).trans_lt (hK.trans_lt (by norm_num))
    exact isUnit_one_sub_of_norm_lt_one (x:=-K) hn
  let V:=Ring.inverse W
  let R:=R0 * V
  have hVW:V*W=1:=Ring.inverse_mul_cancel W hW
  have hWV:W*V=1:=Ring.mul_inverse_cancel W hW
  have hrDom:∀ x,R x∈D:=fun x=>actual_scaled_D_resolvent_domain T d hd z hz (V x)
  refine ⟨R,hrDom,?_,?_⟩
  · intro x
    have h0:=actual_scaled_D_resolvent_right T d hd z hz (V x)
    have he:actualHardyPositiveRegulator T d φ ⟨R x,hrDom x⟩-z • R x=W (V x):=by
      unfold actualHardyPositiveRegulator
      change (d:ℂ) • actualHardyDerivative T _+actualHardyToeplitz T _ _-z • R0 (V x)=_
      have hID:actualHardyToeplitz T φ ⟨R x,hrDom x⟩=K (V x):=rfl
      rw [hID]
      change (d:ℂ) • actualHardyDerivative T ⟨R0 (V x),_⟩+K (V x)-z • R0 (V x)= V x+ K (V x)
      calc
        _=((d:ℂ) • actualHardyDerivative T ⟨R0 (V x),hrDom x⟩-z • R0 (V x))+K (V x):=by abel
        _=_:=by rw [h0]
    rw [he]
    exact congrArg (fun A:H→L[ℂ]H=>A x) hWV
  · intro f
    let y:H:=(d:ℂ) • actualHardyDerivative T f-z • (f:H)
    have h0:R0 y=f:=actual_scaled_D_resolvent_left T d z hz f
    have h1:actualHardyDResolventToDomain T d hd z hz y=f:=Subtype.ext h0
    have hK':K y=actualHardyToeplitz T φ f:=by
      change actualHardyToeplitz T φ (actualHardyDResolventToDomain T d hd z hz y)=_
      rw [h1]
    have he:actualHardyPositiveRegulator T d φ f-z • (f:H)=W y:=by
      change (d:ℂ) • actualHardyDerivative T f+actualHardyToeplitz T φ f-z • (f:H)=y+K y
      rw [hK']
      unfold y
      abel
    rw [he]
    change R0 (V (W y))=_
    have h:=congrArg (fun A:H→L[ℂ]H=>A y) hVW
    change V (W y)=y at h
    rw [h,h0]

#print axioms BOActual.actual_Hardy_positive_regulator_symmetric
#print axioms BOActual.actual_Hardy_high_perturbation_linear_bound
#print axioms BOActual.actual_Hardy_positive_regulator_high_resolvent_exists
end BOActual
