import ScottSmoothedRepulsionActual

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

def coulombR (τ : ℝ) (c x : Space) : ℝ := Real.sqrt (τ^2 + ‖x-c‖^2)
def smoothedCoulomb (s τ : ℝ) (c x : Space) : ℝ := s / coulombR τ c x

theorem coulombR_pos {τ : ℝ} (hτ : 0<τ) (c x : Space) : 0<coulombR τ c x := by
  unfold coulombR
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (sq_nonneg _))

theorem coulombR_sq (τ : ℝ) (c x : Space) : coulombR τ c x ^ 2 = τ ^ 2 + ‖x-c‖^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem coulombR_contDiff {τ : ℝ} (hτ : 0<τ) (c : Space) : ContDiff ℝ 2 (coulombR τ c) := by
  apply ContDiff.sqrt
  · exact contDiff_const.add (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const : ContDiff ℝ 2 (fun x : Space => x-c)))
  · intro x
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (sq_nonneg ‖x-c‖)).ne'

theorem smoothedCoulomb_contDiff {τ : ℝ} (hτ : 0<τ) (s : ℝ) (c : Space) :
    ContDiff ℝ 2 (smoothedCoulomb s τ c) :=
  contDiff_const.div (coulombR_contDiff hτ c) (fun x => (coulombR_pos hτ c x).ne')

theorem line_hasDerivAt (x e : Space) : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x

theorem actual_dirDeriv_eq_line (f : Space → ℝ) (hf : Differentiable ℝ f) (x e : Space) :
    realDirDeriv f e x = deriv (fun t : ℝ => f (x+t • e)) 0 := by
  have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • e) := by
    simpa using (hf x).hasFDerivAt
  have h : HasDerivAt (f ∘ (fun t : ℝ => x+t • e)) (fderiv ℝ f x e) 0 :=
    hF.comp_hasDerivAt (0:ℝ) (line_hasDerivAt x e)
  simpa [Function.comp_def,realDirDeriv] using h.deriv.symm

theorem coulombR_line_derivative {τ : ℝ} (hτ : 0<τ) (c x e : Space) :
    HasDerivAt (fun t : ℝ => coulombR τ c (x+t • e))
      (⟪x-c,e⟫_ℝ/coulombR τ c x) 0 := by
  have hbase := ((line_hasDerivAt x e).sub_const c).norm_sq.const_add (τ^2)
  have hw : (τ^2 + ‖x + (0:ℝ) • e-c‖^2) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ) (sq_nonneg _)).ne'
  have hh := hbase.sqrt hw
  convert hh using 1
  simp only [zero_smul,add_zero]
  unfold coulombR
  have hpos := coulombR_pos hτ c x
  unfold coulombR at hpos
  field_simp [hpos.ne']

theorem smoothedCoulomb_dirDeriv {τ : ℝ} (hτ : 0<τ) (s : ℝ) (c x e : Space) :
    realDirDeriv (smoothedCoulomb s τ c) e x = -s*⟪x-c,e⟫_ℝ/(coulombR τ c x)^3 := by
  rw [actual_dirDeriv_eq_line _ ((smoothedCoulomb_contDiff hτ s c).differentiable (by norm_num))]
  have h := (hasDerivAt_const (0:ℝ) s).div (coulombR_line_derivative hτ c x e)
    (by simp only [zero_smul,add_zero];exact (coulombR_pos hτ c x).ne')
  convert h.deriv using 1
  simp only [zero_smul,add_zero,zero_mul,zero_sub]
  field_simp [(coulombR_pos hτ c x).ne'] <;> ring

theorem smoothedCoulomb_second_dirDeriv {τ : ℝ} (hτ : 0<τ) (s : ℝ) (c x e : Space) :
    realDirDeriv (realDirDeriv (smoothedCoulomb s τ c) e) e x =
      -s * ‖e‖^2/(coulombR τ c x)^3 + 3*s*⟪x-c,e⟫_ℝ^2/(coulombR τ c x)^5 := by
  rw [actual_dirDeriv_eq_line _
    ((smooth_realDirDeriv_contDiff _ (smoothedCoulomb_contDiff hτ s c) e).differentiable (by norm_num))]
  simp_rw [smoothedCoulomb_dirDeriv hτ]
  have hv : HasDerivAt (fun t : ℝ => ⟪x+t • e-c,e⟫_ℝ) (‖e‖^2) 0 := by
    simpa [inner_zero_right, real_inner_self_eq_norm_sq] using
      (((line_hasDerivAt x e).sub_const c).inner ℝ (hasDerivAt_const (0:ℝ) e))
  have hr := coulombR_line_derivative hτ c x e
  have h := (hv.const_mul (-s)).div (hr.fun_pow 3)
    (by simp only [zero_smul,add_zero];exact pow_ne_zero 3 (coulombR_pos hτ c x).ne')
  convert h.deriv using 1
  simp only [zero_smul,add_zero,Nat.cast_ofNat]
  field_simp [(coulombR_pos hτ c x).ne'] <;> ring

theorem actual_smoothedCoulomb_laplacian {τ : ℝ} (hτ : 0<τ) (s : ℝ) (c x : Space) :
    tagLaplacian (smoothedCoulomb s τ c) x = -3*s*τ^2/(coulombR τ c x)^5 := by
  have hb : ∀ i : Fin 3, ‖tagBasis i‖ = 1 := by
    intro i; exact (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
  have hsq : ∑ i : Fin 3, ⟪x-c,tagBasis i⟫_ℝ^2 = ‖x-c‖^2 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left (x-c)
  unfold tagLaplacian
  simp_rw [smoothedCoulomb_second_dirDeriv hτ, hb, one_pow, mul_one]
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR := coulombR_sq τ c x
  field_simp [(coulombR_pos hτ c x).ne']
  rw [hR]
  push_cast
  ring

theorem actual_smoothedCoulomb_superharmonic {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ) (c x : Space) :
    tagLaplacian (smoothedCoulomb s τ c) x ≤ 0 := by
  rw [actual_smoothedCoulomb_laplacian hτ]
  exact div_nonpos_of_nonpos_of_nonneg (by have h := mul_nonneg hs (sq_nonneg τ); nlinarith) (pow_nonneg (coulombR_pos hτ c x).le _)

end
end ScottFourier
#print axioms ScottFourier.actual_smoothedCoulomb_laplacian
#print axioms ScottFourier.actual_smoothedCoulomb_superharmonic
