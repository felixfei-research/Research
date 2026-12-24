import BOActualHardyKernelGeometry

/-! The actual normalized Hardy kernel diagonal (manuscript Eq. (6)).
A single use of its literal shift decomposition replaces the double
geometric coefficient summation: the identity is exact for the
bounded weak limit and independent of any self-adjoint closure of
the zero-dispersion operator. -/
set_option maxHeartbeats 2200000
noncomputable section
open ContinuousLinearMap Filter Topology
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_hardy_diagonal_scalar_algebra (c b d m x y t:ℂ)
    (hm:m≠0) (hc:c≠0) (hcd:c^2=1-d*b)
    (ht:t=c^2*m+c*b*x+c*d*y+d*b*(t+x*y/m)):
    t=(c*m+d*y)*(c*m+b*x)/(c^2*m) := by
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) hm)).mpr
  calc
    t*(c^2*m)=m*(t-d*b*t):=by rw [hcd];ring
    _=m*(c^2*m+c*b*x+c*d*y+d*b*(x*y/m)):=by
      congr 1
      linear_combination ht
    _=(c*m+d*y)*(c*m+b*x):=by field_simp [hm];ring

theorem actual_hardy_kernel_diagonal
    (T B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hb:‖b‖<1)
    (hm:actualPair (T e) e≠0)
    (hComp:∀ f g,actualPair (T (B f)) (B g)=actualPair (T f) g+
      actualPair (T (B f)) e*actualPair (T e) (B g)/(actualPair (T e) e)):
    actualPair (T (actualHardyKernel B e b)) (actualHardyKernel B e b)=
      (actualPair (T e) (actualHardyKernel B e b)/(actualHardyNormalization b:ℂ))*
      (actualPair (T (actualHardyKernel B e b)) e/(actualHardyNormalization b:ℂ))/
      actualPair (T e) e := by
  let v:=actualHardyKernel B e b
  let c:ℂ:=actualHardyNormalization b
  let m:=actualPair (T e) e
  let x:=actualPair (T (B v)) e
  let y:=actualPair (T e) (B v)
  let t:=actualPair (T v) v
  have hcR:0<actualHardyNormalization b:=actual_hardy_normalization_pos b hb
  have hc:c≠0:=Complex.ofReal_ne_zero.mpr hcR.ne'
  have hcc:conj c=c:=by simp [c]
  have hcd:c^2=1-conj b*b:=by
    rw [Complex.conj_mul']
    have hpos:0≤1-‖b‖^2:=by nlinarith [norm_nonneg b]
    have hr:actualHardyNormalization b ^ 2=1-‖b‖^2:=Real.sq_sqrt hpos
    change ((actualHardyNormalization b:ℝ):ℂ)^2=1-((‖b‖:ℝ):ℂ)^2
    exact_mod_cast hr
  have hv:v=c • e+b • B v:=actual_hardy_kernel_decomp B e b hB he hb
  have hRow:actualPair (T v) e=c*m+b*x:=by
    conv_lhs=>rw [hv]
    simp only [map_add,map_smul,actualPair,inner_add_right,inner_smul_right,m,x]
  have hCol:actualPair (T e) v=c*m+conj b*y:=by
    conv_lhs=>rw [hv]
    simp only [actualPair,inner_add_left,inner_smul_left,m,y,Complex.star_def,hcc]
  have hDiag:t=c^2*m+c*b*x+c*conj b*y+conj b*b*(t+x*y/m):=by
    change actualPair (T v) v=_
    conv_lhs=>rw [hv]
    simp only [map_add,map_smul,actualPair,inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,
      Complex.star_def,hcc]
    have hC:=hComp v v
    change inner ℂ (B v) (T (B v))=t+x*y/m at hC
    rw [hC]
    unfold m x y actualPair
    ring
  have hAlg:=actual_hardy_diagonal_scalar_algebra c b (conj b) m x y t hm hc hcd hDiag
  change t=(actualPair (T e) v/c)*(actualPair (T v) e/c)/m
  rw [hRow,hCol,hAlg]
  field_simp [hc,hm]
  <;> ring

theorem actual_hardy_column_product_bound
    (T B:H→L[ℂ]H) (e:H) (b:ℂ)
    (hB:∀ x,‖B x‖=‖x‖) (he:‖e‖=1) (hOrth:B.adjoint e=0) (hb:‖b‖<1)
    (hm:actualPair (T e) e≠0)
    (hComp:∀ f g,actualPair (T (B f)) (B g)=actualPair (T f) g+
      actualPair (T (B f)) e*actualPair (T e) (B g)/(actualPair (T e) e)):
    ‖(actualPair (T e) (actualHardyKernel B e b)/(actualHardyNormalization b:ℂ))*
      (actualPair (T (actualHardyKernel B e b)) e/(actualHardyNormalization b:ℂ))‖≤
      ‖T‖*‖actualPair (T e) e‖ := by
  let v:=actualHardyKernel B e b
  let c:ℂ:=actualHardyNormalization b
  let m:=actualPair (T e) e
  have hv:‖v‖=1:=actual_hardy_kernel_norm B e b hB he hOrth hb
  have heq:actualPair (T v) v=(actualPair (T e) v/c)*(actualPair (T v) e/c)/m:=
    actual_hardy_kernel_diagonal T B e b hB he hb hm hComp
  have heq':(actualPair (T e) v/c)*(actualPair (T v) e/c)=actualPair (T v) v*m:=
    ((eq_div_iff hm).mp heq).symm
  change ‖(actualPair (T e) v/c)*(actualPair (T v) e/c)‖≤‖T‖*‖m‖
  rw [heq',norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖actualPair (T v) v‖≤‖v‖*‖T v‖:=norm_inner_le_norm _ _
    _≤‖v‖*(‖T‖*‖v‖):=mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _=‖T‖:=by rw [hv,mul_one,one_mul]

#print axioms BOActual.actual_hardy_diagonal_scalar_algebra
#print axioms BOActual.actual_hardy_kernel_diagonal
#print axioms BOActual.actual_hardy_column_product_bound
end BOActual
