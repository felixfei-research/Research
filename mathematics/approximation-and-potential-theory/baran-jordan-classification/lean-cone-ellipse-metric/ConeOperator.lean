import WarpedMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace BaranSpin
open Matrix
open scoped BigOperators

def rad2 {k : ℕ} (y : Fin k → ℝ) := ∑ i, y i ^ 2

def ballMatrix {k : ℕ} (y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 + (1-rad2 y)⁻¹ • vecMulVec y y

def inverseBallMatrix {k : ℕ} (y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - vecMulVec y y

theorem ballMatrix_mul_inverse {k : ℕ} (y : Fin k → ℝ) (hy : rad2 y < 1) :
    ballMatrix y * inverseBallMatrix y = 1 := by
  unfold ballMatrix inverseBallMatrix
  rw [add_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,
    vecMulVec_mul_vecMulVec]
  have hd : dotProduct y y = rad2 y := by
    simp only [rad2,dotProduct,pow_two]
  rw [hd]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul]
  have hne : 1-rad2 y ≠ 0 := (sub_pos.mpr hy).ne'
  field_simp
  <;> ring

theorem inverseBallMatrix_det {k : ℕ} (y : Fin k → ℝ) :
    (inverseBallMatrix y).det = 1-rad2 y := by
  have HM := Matrix.det_one_sub_mul_comm (Matrix.replicateCol Unit y) (Matrix.replicateRow Unit y)
  rw [← vecMulVec_eq Unit] at HM
  rw [inverseBallMatrix, HM, Matrix.det_unique]
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply,
    Matrix.replicateRow_apply,Matrix.replicateCol_apply,rad2,pow_two]

theorem ballMatrix_det {k : ℕ} (y : Fin k → ℝ) (hy : rad2 y < 1) :
    (ballMatrix y).det = (1-rad2 y)⁻¹ := by
  have H := congrArg Matrix.det (ballMatrix_mul_inverse y hy)
  rw [Matrix.det_mul,Matrix.det_one,inverseBallMatrix_det] at H
  apply mul_right_cancel₀ (sub_pos.mpr hy).ne'
  rw [H,inv_mul_cancel₀ (sub_pos.mpr hy).ne']

#print axioms ballMatrix_det
end BaranSpin
end

noncomputable section
namespace BaranSpin

def radialDensity (k : ℕ) (p : ℝ) : ℝ :=
  p^(((k:ℝ)-1)/2) * (1-p)^(-(1/2:ℝ))

def radialFlux (k : ℕ) (p : ℝ) : ℝ :=
  radialDensity k p * (p*(1-p))

theorem radialFlux_hasDerivAt (k : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    HasDerivAt (radialFlux k)
      (radialDensity k p * ((((k:ℝ)+1)/2)*(1-p)-p/2)) p := by
  let m : ℝ := ((k:ℝ)-1)/2
  have hn : 0 < 1-p := sub_pos.mpr h1
  have hA : HasDerivAt (fun x : ℝ => x^m) (m*p^(m-1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp.ne')
  have hB := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
  have hC : HasDerivAt (fun x : ℝ => (1-x)^(-(1/2:ℝ)))
      ((1/2:ℝ)*(1-p)^(-(1/2:ℝ)-1)) p := by
    convert hB.rpow_const (p := -(1/2:ℝ)) (Or.inl hn.ne') using 1 <;> simp [id] <;> ring
  have hD : HasDerivAt (fun x : ℝ => x*(1-x)) (1-2*p) p := by
    convert (hasDerivAt_id p).mul hB using 1 <;> simp [id] <;> ring
  have H := (hA.mul hC).mul hD
  convert H using 1
  dsimp [radialDensity,m]
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hn,Real.rpow_one]
  field_simp
  <;> ring
#print axioms radialFlux_hasDerivAt
end BaranSpin
end

noncomputable section
namespace BaranSpin
open Matrix
open scoped BigOperators

def shiftY {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (t : ℝ) : Fin k → ℝ :=
  fun j => y j + if j=i then t else 0

def ballDensity {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  (1-rad2 y)^(-(1/2:ℝ))

def angularFlux {k : ℕ} (y : Fin k → ℝ) (i j : Fin k) : ℝ :=
  ballDensity y * inverseBallMatrix y i j

theorem rad2_shiftY {k : ℕ} (y : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    rad2 (shiftY y i t) = rad2 y + 2*y i*t+t^2 := by
  classical
  have H (j : Fin k) : shiftY y i t j ^ 2 =
      y j ^ 2 + if j=i then 2*y i*t+t^2 else 0 := by
    by_cases h : j=i
    · subst j; simp [shiftY]; ring
    · simp [shiftY,h]
  simp only [rad2,H,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem angularFlux_deriv {k : ℕ} (y : Fin k → ℝ) (i j : Fin k) (hy : rad2 y < 1) :
    HasDerivAt (fun t : ℝ => angularFlux (shiftY y i t) i j)
      (ballDensity y * (y i/(1-rad2 y)*inverseBallMatrix y i j -
        (y j + if j=i then y i else 0))) 0 := by
  classical
  have hpos : 0 < 1-rad2 y := sub_pos.mpr hy
  have hR : HasDerivAt (fun t : ℝ => 1-rad2 (shiftY y i t)) (-2*y i) 0 := by
    simp_rw [rad2_shiftY]
    convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      (((hasDerivAt_const (0:ℝ) (rad2 y)).add
        ((hasDerivAt_id (0:ℝ)).const_mul (2*y i))).add ((hasDerivAt_id (0:ℝ)).pow 2))) using 1
    norm_num
  have h0 : shiftY y i 0 = y := by ext j; simp [shiftY]
  have hD := hR.rpow_const (p := -(1/2:ℝ)) (Or.inl (show 1-rad2 (shiftY y i 0) ≠ 0 by simpa only [h0] using hpos.ne'))
  have hi : HasDerivAt (fun t : ℝ => shiftY y i t i) 1 0 := by
    simpa [shiftY] using ((hasDerivAt_id (0:ℝ)).const_add (y i))
  have hj : HasDerivAt (fun t : ℝ => shiftY y i t j) (if j=i then 1 else 0) 0 := by
    by_cases e : j=i
    · simpa [e] using hi
    · simp only [shiftY,e,if_false,add_zero]
      exact hasDerivAt_const 0 _
  have hP := (hasDerivAt_const (0:ℝ) ((1 : Matrix (Fin k) (Fin k) ℝ) i j)).sub (hi.mul hj)
  unfold angularFlux
  simp only [inverseBallMatrix,Matrix.sub_apply,vecMulVec_apply]
  convert hD.mul hP using 1
  simp only [Pi.sub_apply,Pi.mul_apply,h0,ballDensity]
  rw [Real.rpow_sub hpos,Real.rpow_one]
  split <;> ring

theorem angularFlux_sum {k : ℕ} (y : Fin k → ℝ) (j : Fin k) (hy : rad2 y < 1) :
    (∑ i : Fin k, deriv (fun t : ℝ => angularFlux (shiftY y i t) i j) 0) =
      ballDensity y * (-(k:ℝ)*y j) := by
  classical
  simp_rw [(angularFlux_deriv y _ _ hy).deriv, ← Finset.mul_sum]
  congr 1
  have HS : (∑ i : Fin k, y i/(1-rad2 y)*inverseBallMatrix y i j) = y j := by
    simp only [inverseBallMatrix, Matrix.sub_apply,vecMulVec_apply,Matrix.one_apply,
      mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have H (i : Fin k) : y i / (1-rad2 y) * (y i*y j) =
        (y i)^2 * (y j/(1-rad2 y)) := by ring
    simp_rw [H,← Finset.sum_mul]
    change y j / (1-rad2 y) - rad2 y * (y j/(1-rad2 y)) = y j
    field_simp [(sub_pos.mpr hy).ne']
    <;> ring
  rw [Finset.sum_sub_distrib,HS,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

#print axioms angularFlux_sum
end BaranSpin
end

noncomputable section
namespace BaranSpin
open Matrix
open scoped BigOperators

/-- Actual coordinate density of the warped block metric, radial and angular. -/
def coneVolume {k : ℕ} (p : ℝ) (y : Fin k → ℝ) : ℝ :=
  radialDensity k p * ballDensity y

/-- Coordinate divergence form of Δ on the original affine coordinate z_j=p*y_j.
The two fluxes are the inverse-metric entries applied to the actual derivatives
of p*y_j. The block density and inverse derive from the ellipse metric. -/
def coneLaplaceLinear {k : ℕ} (p : ℝ) (y : Fin k → ℝ) (j : Fin k) : ℝ :=
  (deriv (fun q => coneVolume q y * (q*(1-q)) * y j) p +
    ∑ i : Fin k, deriv (fun t =>
      coneVolume p (shiftY y i t) * (p⁻¹ * inverseBallMatrix (shiftY y i t) i j) * p) 0) /
    coneVolume p y

theorem coneLaplaceLinear_formula {k : ℕ} (p : ℝ) (y : Fin k → ℝ) (j : Fin k)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    coneLaplaceLinear p y j = (1-(k:ℝ))/2*y j-(1+(k:ℝ)/2)*(p*y j) := by
  have hRad : (fun q => coneVolume q y * (q*(1-q)) * y j) =
    fun q => radialFlux k q * (ballDensity y*y j) := by
    funext q
    unfold coneVolume radialFlux
    ring
  have hAng (i : Fin k) : (fun t =>
      coneVolume p (shiftY y i t) * (p⁻¹ * inverseBallMatrix (shiftY y i t) i j) * p) =
      fun t => radialDensity k p * angularFlux (shiftY y i t) i j := by
    funext t
    unfold coneVolume angularFlux
    field_simp [hp.ne']
  unfold coneLaplaceLinear
  rw [hRad,((radialFlux_hasDerivAt k p hp h1).mul_const _).deriv]
  simp_rw [hAng,((angularFlux_deriv y _ _ hy).const_mul _).deriv]
  simp_rw [← Finset.mul_sum]
  have HL := angularFlux_sum y j hy
  simp_rw [(angularFlux_deriv y _ _ hy).deriv] at HL
  rw [← Finset.mul_sum] at HL
  rw [HL]
  have hρ : 0 < radialDensity k p :=
    mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (sub_pos.mpr h1) _)
  have hB : 0 < ballDensity y := Real.rpow_pos_of_pos (sub_pos.mpr hy) _
  unfold coneVolume
  field_simp [hρ.ne',hB.ne']
  <;> ring
#print axioms coneLaplaceLinear_formula
end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped BigOperators

/-- Direct counterexample at four actual interior points, to all affine images
of the original affine coordinate z_j under the derived metric operator. -/
theorem actual_cone_operator_not_affine {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    ¬ ∃ a b : ℝ, ∃ c : Fin k → ℝ, ∀ p y,
      0 < p → p < 1 → rad2 y < 1 →
      coneLaplaceLinear p y j = a + b*p + ∑ i, c i*(p*y i) := by
  classical
  rintro ⟨a,b,c,h⟩
  let e (t : ℝ) : Fin k → ℝ := fun i => if i=j then t else 0
  have he (t : ℝ) : rad2 (e t) = t^2 := by
    unfold rad2 e
    simp only [ite_pow,zero_pow (show (2:ℕ) ≠ 0 by decide),Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
  have H (p t : ℝ) (hp : 0 < p) (h1 : p < 1) (ht : t^2 < 1) :
      (1-(k:ℝ))/2*t-(1+(k:ℝ)/2)*(p*t) = a+b*p+c j*(p*t) := by
    have ht' : rad2 (e t) < 1 := by rwa [he]
    have Q := h p (e t) hp h1 ht'
    rw [coneLaplaceLinear_formula p (e t) j hp h1 ht'] at Q
    simpa only [e,if_pos rfl,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using Q
  have hA := H (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hB := H (1/3) (-1/2) (by norm_num) (by norm_num) (by norm_num)
  have hC := H (2/3) (1/4) (by norm_num) (by norm_num) (by norm_num)
  have hD := H (2/3) (-1/4) (by norm_num) (by norm_num) (by norm_num)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith
#print axioms actual_cone_operator_not_affine
end BaranSpin
end

noncomputable section
namespace BaranSpin
open Matrix
open scoped BigOperators RealInnerProductSpace

def warpedBlockMatrix {k : ℕ} (p : ℝ) (y : Fin k → ℝ) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (fun _ _ => (p*(1-p))⁻¹) 0 0 (p • ballMatrix y)

theorem coneVolume_positive {k : ℕ} (p : ℝ) (y : Fin k → ℝ)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    0 < coneVolume p y :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (sub_pos.mpr h1) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hy) _)

theorem coneVolume_sq_det {k : ℕ} (p : ℝ) (y : Fin k → ℝ)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    coneVolume p y ^ 2 = (warpedBlockMatrix p y).det := by
  rw [warpedBlockMatrix,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique,
    Matrix.det_smul,Fintype.card_fin,ballMatrix_det y hy]
  unfold coneVolume radialDensity ballDensity
  repeat rw [mul_pow]
  have twice (x a : ℝ) (hx : 0 ≤ x) : (x^a)^2 = x^(a*(2:ℝ)) := by
    rw [Real.rpow_mul hx,Real.rpow_two]
  rw [twice _ _ hp.le,twice _ _ (sub_pos.mpr h1).le,twice _ _ (sub_pos.mpr hy).le]
  rw [show (((k:ℝ)-1)/2)*(2:ℝ) = (k:ℝ)-1 by ring,
    show (-(1/2:ℝ))*(2:ℝ) = -1 by norm_num]
  rw [Real.rpow_sub hp,Real.rpow_natCast,Real.rpow_one,
    Real.rpow_neg_one,Real.rpow_neg_one,mul_inv]
  field_simp [hp.ne',(sub_pos.mpr h1).ne',(sub_pos.mpr hy).ne']

theorem coneVolume_is_positive_sqrt_det {k : ℕ} (p : ℝ) (y : Fin k → ℝ)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    coneVolume p y = Real.sqrt ((warpedBlockMatrix p y).det) := by
  rw [← coneVolume_sq_det _ _ hp h1 hy, Real.sqrt_sq (coneVolume_positive _ _ hp h1 hy).le]

theorem euclidean_ballMetric_matrix {k : ℕ} (y d : EuclideanSpace ℝ (Fin k)) :
    ballMetric y d = dotProduct (fun i => d i)
      ((ballMatrix (fun i => y i)).mulVec (fun i => d i)) := by
  unfold ballMetric ballMatrix
  rw [add_mulVec, one_mulVec,smul_mulVec,vecMulVec_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, dotProduct,rad2,pow_two]
  have H : (∑ i : Fin k, d i*y i) = ∑ i : Fin k, y i*d i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn (u : EuclideanSpace ℝ (Fin k)) : ‖u‖*‖u‖ = ∑ i, u i*u i := by
    rw [← pow_two, ← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real]
  rw [H,hn d,hn y]
  change _ + _ / _ = _ + (1 - ∑ x, y x*y x)⁻¹ * ((∑ x, y x*d x) * ∑ x, y x*d x)
  ring

#print axioms coneVolume_is_positive_sqrt_det
#print axioms euclidean_ballMetric_matrix
end BaranSpin
end

noncomputable section
namespace BaranSpin
open Matrix

def inverseWarpedBlock {k : ℕ} (p : ℝ) (y : Fin k → ℝ) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (fun _ _ => p*(1-p)) 0 0 (p⁻¹ • inverseBallMatrix y)

theorem warpedBlock_mul_inverse {k : ℕ} (p : ℝ) (y : Fin k → ℝ)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    warpedBlockMatrix p y * inverseWarpedBlock p y = 1 := by
  rw [warpedBlockMatrix,inverseWarpedBlock,Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  have h11 : Matrix.of (fun (_ _ : Unit) => (p*(1-p))⁻¹) *
      Matrix.of (fun (_ _ : Unit) => p*(1-p)) = 1 := by
    ext i j
    cases i; cases j
    simp [Matrix.mul_apply, hp.ne',(sub_pos.mpr h1).ne']
    field_simp [hp.ne',(sub_pos.mpr h1).ne']
  have h22 : (p • ballMatrix y) * (p⁻¹ • inverseBallMatrix y) = 1 := by
    rw [smul_mul_assoc,mul_smul_comm,ballMatrix_mul_inverse y hy,smul_smul,
      mul_inv_cancel₀ hp.ne',one_smul]
  rw [h22, ← Matrix.fromBlocks_one]
  congr 1

#print axioms warpedBlock_mul_inverse
end BaranSpin
end

noncomputable section
namespace BaranSpin
open Matrix Set Filter
open scoped BigOperators Topology

def actualMetricConeLaplaceLinear {k : ℕ} (p : ℝ) (y : Fin k → ℝ) (j : Fin k) : ℝ :=
  (deriv (fun q => Real.sqrt ((warpedBlockMatrix q y).det) *
      inverseWarpedBlock q y (.inl ()) (.inl ()) * y j) p +
    ∑ i : Fin k, deriv (fun t =>
      Real.sqrt ((warpedBlockMatrix p (shiftY y i t)).det) *
      inverseWarpedBlock p (shiftY y i t) (.inr i) (.inr j) * p) 0) /
    Real.sqrt ((warpedBlockMatrix p y).det)

theorem actualMetricConeLaplaceLinear_eq {k : ℕ} (p : ℝ) (y : Fin k → ℝ) (j : Fin k)
    (hp : 0 < p) (h1 : p < 1) (hy : rad2 y < 1) :
    actualMetricConeLaplaceLinear p y j = coneLaplaceLinear p y j := by
  have hR : (fun q => Real.sqrt ((warpedBlockMatrix q y).det) *
      inverseWarpedBlock q y (.inl ()) (.inl ()) * y j) =ᶠ[𝓝 p]
    fun q => coneVolume q y * (q*(1-q)) * y j := by
    filter_upwards [Ioo_mem_nhds hp h1] with q hq
    rw [← coneVolume_is_positive_sqrt_det q y hq.1 hq.2 hy]
    rfl
  have hA (i : Fin k) : (fun t =>
      Real.sqrt ((warpedBlockMatrix p (shiftY y i t)).det) *
      inverseWarpedBlock p (shiftY y i t) (.inr i) (.inr j) * p) =ᶠ[𝓝 0]
    fun t => coneVolume p (shiftY y i t) *
      (p⁻¹ * inverseBallMatrix (shiftY y i t) i j) * p := by
    have hc : Continuous (fun t => rad2 (shiftY y i t)) := by
      simp_rw [rad2_shiftY]
      fun_prop
    have hh : (fun t => rad2 (shiftY y i t)) 0 < 1 := by
      change rad2 (shiftY y i 0) < 1
      simpa [rad2_shiftY] using hy
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hh)] with t ht
    rw [← coneVolume_is_positive_sqrt_det p (shiftY y i t) hp h1 ht]
    rfl
  unfold actualMetricConeLaplaceLinear coneLaplaceLinear
  rw [hR.deriv_eq, ← coneVolume_is_positive_sqrt_det p y hp h1 hy]
  simp_rw [(hA _).deriv_eq]

theorem actual_metric_affine_layer_failure {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    ¬ ∃ a b : ℝ, ∃ c : Fin k → ℝ, ∀ p y,
      0 < p → p < 1 → rad2 y < 1 →
      actualMetricConeLaplaceLinear p y j = a + b*p + ∑ i, c i*(p*y i) := by
  rintro ⟨a,b,c,H⟩
  apply actual_cone_operator_not_affine hk j
  exact ⟨a,b,c,fun p y hp h1 hy => actualMetricConeLaplaceLinear_eq p y j hp h1 hy ▸
    H p y hp h1 hy⟩
#print axioms actual_metric_affine_layer_failure
end BaranSpin
end
