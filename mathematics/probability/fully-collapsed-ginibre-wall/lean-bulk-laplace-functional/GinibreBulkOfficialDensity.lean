import GinibreBulkOfficialKernel

open MeasureTheory Set Filter Matrix Polynomial
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkPhysicalPoint (n : ℕ) (y₀ a : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((a+x.1/bulkN n:ℝ):ℂ) + ((bulkChart (bulkN n) y₀ x.2:ℝ):ℂ)*Complex.I

def bulkModeRowScale (n : ℕ) (a : ℝ) (i : Fin (n+1)) : ℝ :=
  Real.exp (-(bulkN n)*a^2/2) * √(bulkN n) * √(wallNorm (bulkN n) i.val)

lemma bulkOfficialPhi_row_scale (n : ℕ) (y₀ a u v : ℝ) (i : Fin (n+1)) :
    weightedVals (bulkN n) (fun j : Fin (n+1) => qN (bulkN n) j.val) a (-Complex.I) i
      (bulkPhysicalPoint n y₀ a (u,v)) =
      ((bulkModeRowScale n a i:ℝ):ℂ) * bulkOfficialPhi n y₀ a u v i := by
  let N := bulkN n
  let y := bulkChart N y₀ v
  have hN : 0 < N := bulkN_pos n
  have hg : ‖((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I‖^2 = (a+u/N)^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  have hz : (-Complex.I)*(((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I-(a:ℂ)) = (y:ℂ)-(u/N:ℝ)*Complex.I := by
    push_cast
    linear_combination -(y:ℂ)*Complex.I_sq
  unfold weightedVals
  change (qN N i.val).eval ((-Complex.I)*(((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I-a)) *
      gaussFactor N (((a+u/N:ℝ):ℂ)+(y:ℂ)*Complex.I) = _
  rw [hz]
  unfold bulkOfficialPhi bulkModeRowScale bulkFactor shiftedMode gaussFactor
  change _ = (((Real.exp (-N*a^2/2)*√N*√(wallNorm N i.val)):ℝ):ℂ) *
    (((Real.exp (-a*u-u^2/(2*N)) * (√N)⁻¹ : ℝ):ℂ) *
      (((qN N i.val).eval ((y:ℂ)-(u/N:ℝ)*Complex.I) *
        (Real.exp (-N*‖(y:ℂ)‖^2/2):ℂ)) / (√(wallNorm N i.val):ℂ)))
  rw [hg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he : Real.exp (-N*((a+u/N)^2+y^2)/2) =
    Real.exp (-N*a^2/2)*Real.exp (-a*u-u^2/(2*N))*Real.exp (-N*y^2/2) := by
    simp_rw [← Real.exp_add]
    congr 1
    field_simp [hN.ne']
    <;> ring
  rw [he]
  push_cast
  have hn : ((√N:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have hi : ((√(wallNorm N i.val):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (wallNorm_pos N hN i.val)).ne'
  field_simp [hn,hi]
  <;> ring

theorem bulk_actual_wall_density_identity (n : ℕ) (y₀ a : ℝ) (x : Fin (n+1) → ℝ × ℝ) :
    ((dens (bulkN n) (fun j => bulkPhysicalPoint n y₀ a (x j)) : ℝ):ℂ) =
      ((∏ i : Fin (n+1), (bulkModeRowScale n a i:ℂ))^2) *
        ((Matrix.of (fun i j => bulkKernelFinite n y₀ a (x i).1 (x i).2 (x j).1 (x j).2)).det *
          (wallGramExp (n+1) (bulkN n) a).det) := by
  let N := bulkN n
  let W := wallGramExp (n+1) N a
  let F : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j => bulkOfficialPhi n y₀ a (x j).1 (x j).2 i
  let D := Matrix.diagonal (fun i : Fin (n+1) => (bulkModeRowScale n a i:ℂ))
  let K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of
    (fun i j => bulkKernelFinite n y₀ a (x i).1 (x i).2 (x j).1 (x j).2)
  have hd (i : Fin (n+1)) : (qN N i.val).natDegree = i.val := (qN_deg_monic N (bulkN_pos n) i.val).1
  have hm (i : Fin (n+1)) : (qN N i.val).Monic := (qN_deg_monic N (bulkN_pos n) i.val).2
  have hnorm : ‖-Complex.I‖ = 1 := by rw [norm_neg,Complex.norm_I]
  rw [rawDens N _ hd hm a (-Complex.I) hnorm]
  have hx : vals (weightedVals N (fun i : Fin (n+1) => qN N i.val) a (-Complex.I))
      (fun j => bulkPhysicalPoint n y₀ a (x j)) = D*F := by
    ext i j
    unfold D
    rw [Matrix.diagonal_mul,vals]
    exact bulkOfficialPhi_row_scale n y₀ a (x j).1 (x j).2 i
  have hK : K = F.transpose * W⁻¹ * (F.map star) := by
    ext i j
    change bulkKernelFinite n y₀ a (x i).1 (x i).2 (x j).1 (x j).2 = _
    rw [bulk_actual_official_kernel,Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    unfold F W
    rw [Matrix.mul_apply]
    rfl
  have hW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp (bulkOfficialMatrix_isUnit n y₀ a)
  have hKW : K.det * W.det = F.det * star F.det := by
    rw [hK,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show (F.map star).det = star F.det by
        rw [←Matrix.det_transpose,← Matrix.det_conjTranspose]
        rfl]
    rw [mul_assoc F.det, mul_assoc F.det, mul_right_comm W⁻¹.det,Matrix.det_nonsing_inv_mul_det _ hW, one_mul]
  change _ = _ * (K.det*W.det)
  rw [hx,hKW,Matrix.det_mul,Matrix.det_diagonal,StarMul.star_mul,star_prod]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

#print axioms bulk_actual_wall_density_identity
end
end GinibreWall
