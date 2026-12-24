import BrownianReciprocalRigidity

noncomputable section
namespace BrownianCoagulation

/-- Actual mixed normalized moments: the powers A cancel exactly and the
remaining slope ratio is precisely (M/m)^(-1/3). -/
theorem mixed_product_ratio (A m M cplus cminus : ℝ)
    (hA : 0<A) (hm : 0<m) (hM : 0<M) :
    (cplus*m^alpha*A^(-1-alpha))*(cminus*A^(alpha-1)*M^(-alpha))*A^2 =
    cplus*cminus*(M/m)^(-alpha) := by
  have hpow : A^(-1-alpha)*A^(alpha-1)*A^2=1 := by
    rw [← Real.rpow_add hA]
    have he : (-1-alpha)+(alpha-1)=(-2:ℝ) := by ring
    rw [he,Real.rpow_neg hA.le]
    norm_num [Real.rpow_natCast, hA.ne']
  have hmM : m^alpha*M^(-alpha)=(M/m)^(-alpha) := by
    rw [Real.div_rpow hM.le hm.le,Real.rpow_neg hm.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hm alpha)]
  calc
    _ = cplus*cminus*(m^alpha*M^(-alpha))*(A^(-1-alpha)*A^(alpha-1)*A^2) := by ring
    _ = _ := by rw [hmM,hpow,mul_one]

/-- The positive fractional-moment envelopes from the two Beta integrals
imply the exact lower and upper reciprocal-slope bounds in the paper. -/
theorem actual_mixed_slope_bounds (a A m M cplus cminus Lplus Lminus d : ℝ)
    (hA : 0<A) (hm : 0<m) (hM : 0<M) (hp : 0<cplus) (hn : 0<cminus)
    (hLplus : 0≤Lplus) (hLminus : 0≤Lminus)
    (hpluslo : cplus*m^alpha*A^(-1-alpha) ≤ Lplus)
    (hplushi : Lplus ≤ cplus*M^alpha*A^(-1-alpha))
    (hminuslo : cminus*A^(alpha-1)*M^(-alpha) ≤ Lminus)
    (hminushi : Lminus ≤ cminus*A^(alpha-1)*m^(-alpha))
    (hode : a*d=1+Lplus*Lminus*A^2) :
    1+cplus*cminus*(M/m)^(-alpha) ≤ a*d ∧
    a*d ≤ 1+cplus*cminus*(M/m)^alpha := by
  have hlo := mul_le_mul hpluslo hminuslo (by positivity : 0 ≤ cminus*A^(alpha-1)*M^(-alpha)) hLplus
  have hhi := mul_le_mul hplushi hminushi hLminus (by positivity : 0 ≤ cplus*M^alpha*A^(-1-alpha))
  have h1 := mul_le_mul_of_nonneg_right hlo (sq_nonneg A)
  have h2 := mul_le_mul_of_nonneg_right hhi (sq_nonneg A)
  rw [mixed_product_ratio A m M cplus cminus hA hm hM] at h1
  rw [mixed_product_ratio A M m cplus cminus hA hM hm] at h2
  have hswap : (m/M)^(-alpha)=(M/m)^alpha := by
    rw [Real.rpow_neg (by positivity : 0 ≤ m/M), Real.div_rpow hm.le hM.le,Real.div_rpow hM.le hm.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hm alpha),ne_of_gt (Real.rpow_pos_of_pos hM alpha)]
  rw [hswap] at h2
  constructor <;> linarith [hode]

/-- The reciprocal derivative is calculated from the exact positive Laplace ODE. -/
theorem actual_reciprocal_ode {L : ℝ → ℝ} {s a D Lplus Lminus : ℝ}
    (hL : 0<L s) (hD : HasDerivAt L D s) (ha : 0<a)
    (hode : -a*D=(L s)^2+Lplus*Lminus) :
    ∃ d, HasDerivAt (fun x => 1/L x) d s ∧
      a*d=1+Lplus*Lminus*(1/L s)^2 := by
  have hd := (hasDerivAt_const s (1:ℝ)).div hD hL.ne'
  refine ⟨_,hd,?_⟩
  field_simp [hL.ne']
  linarith

#print axioms BrownianCoagulation.mixed_product_ratio
#print axioms BrownianCoagulation.actual_mixed_slope_bounds
#print axioms BrownianCoagulation.actual_reciprocal_ode
end BrownianCoagulation
