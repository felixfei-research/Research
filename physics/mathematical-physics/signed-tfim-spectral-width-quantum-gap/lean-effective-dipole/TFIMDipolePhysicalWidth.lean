import TFIMDipolePhysicalCenter
import TFIMDipoleGaussianMatrixEnergy
import TFIMDipoleGaussianMatrixLimit
import TFIMDipoleOffDiagonalWidthTransfer

namespace SignedTFIM
open MeasureTheory Set Metric Filter Matrix
open scoped RealInnerProductSpace Topology Matrix BigOperators
noncomputable def physicalDipoleMatrix {ι : Type*} [DecidableEq ι]
    (c v : ι → GaussianE) : Matrix ι ι ℝ :=
  fun i j => if i=j then 0 else gaussPhysicalDipole (c i-c j) (v j) (v i)

theorem physicalDipoleMatrix_hermitian {ι : Type*} [DecidableEq ι]
    (c v : ι → GaussianE) : (physicalDipoleMatrix c v).IsHermitian := by
  ext i j
  change (starRingEnd ℝ) (physicalDipoleMatrix c v j i) = physicalDipoleMatrix c v i j
  simp only [starRingEnd_apply, star_trivial, physicalDipoleMatrix]
  by_cases hij : i=j
  · subst j; simp
  simp only [hij,Ne.symm hij,if_false,gaussPhysicalDipole]
  rw [show c j-c i = -(c i-c j) by abel, _root_.norm_neg, inner_neg_left, inner_neg_left,
    real_inner_comm (v i) (v j)]
  ring

theorem physicalDipole_bounds_by_ball_volume {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (c v : ι → GaussianE) (r d : ℝ) (hr : 0<r)
    (hv : ∀ i, ‖v i‖ ≤ d)
    (hsep : ∀ i j, i≠j → 2*r < ‖c i-c j‖) :
    let hJ := physicalDipoleMatrix_hermitian c v
    let s := Finset.univ.image hJ.eigenvalues
    let hs := Finset.univ_nonempty.image hJ.eigenvalues
    let C := 16*gaussNormalization*d^2/(gaussHalfMoment 1 0*volume.real (closedBall (0:GaussianE) r))
    s.max' hs-s.min' hs ≤ C ∧ (∀ i, |hJ.eigenvalues i| ≤ C/2) := by
  classical
  let V := (volume : Measure GaussianE).real (closedBall 0 r)
  let G := gaussHalfMoment 1 0
  have hG : 0<G := gaussHalfMoment_pos
  have hV : 0<V := by
    unfold V
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  let D := G*V^2
  have hD : 0<D := by positivity
  let R (n : ℕ) : Matrix ι ι ℝ := gaussSmearMatrix (((n:ℝ)+1)⁻¹) ((n:ℝ)+1) r c v
  let A (n : ℕ) : Matrix ι ι ℝ := D⁻¹ • R n
  let L := 4*gaussNormalization*d^2/(G*V)
  have hZ := gaussNormalization_pos
  have hL : 0 ≤ L := by positivity
  have hd : 0 ≤ d := (norm_nonneg _).trans (hv (Classical.choice ‹Nonempty ι›))
  have hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hix hjx => ?_)
    have hi : ‖c i-x‖≤r := by rw [norm_sub_rev]; exact hix
    have hj : ‖x-c j‖≤r := hjx
    have ht := norm_add_le (c i-x) (x-c j)
    rw [show c i-x+(x-c j) = c i-c j by abel] at ht
    linarith [hsep i j hij]
  have hQ (n : ℕ) (z : ι → ℝ) : |z ⬝ᵥ (A n *ᵥ z)| ≤ L*∑ i,z i^2 := by
    have hn : (1:ℝ)≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hp : 0<(n:ℝ)+1 := by positivity
    have hb : ((n:ℝ)+1)⁻¹≤(n:ℝ)+1 := (inv_le_one_of_one_le₀ hn).trans hn
    have H := gaussSmear_matrix_uniform_quad (((n:ℝ)+1)⁻¹) ((n:ℝ)+1) r
      (inv_pos.mpr hp) hb c v z hdis
    change |dotProduct z (Matrix.mulVec (R n) z)| ≤ 4*gaussNormalization*V*(∑ i,z i^2*‖v i‖^2) at H
    have hs : (∑ i,z i^2*‖v i‖^2) ≤ d^2*(∑ i,z i^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [mul_comm (d^2)]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hd).2 (hv i)) (sq_nonneg _))
    unfold A
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hD)]
    calc
      _ ≤ D⁻¹*(4*gaussNormalization*V*(∑ i,z i^2*‖v i‖^2)) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ D⁻¹*(4*gaussNormalization*V*(d^2*(∑ i,z i^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
      _ = _ := by dsimp only [D,L]; field_simp [hG.ne',hV.ne'] <;> ring
  have hl (i j : ι) (hij : i≠j) :
      Tendsto (fun n => A n i j) atTop (𝓝 (physicalDipoleMatrix c v i j)) := by
    have h := gaussSmear_entry_tendsto (c i) (c j) (v j) (v i) r hr.le (hsep i j hij)
    rw [dipole_hessian_closedBalls_center (c i) (c j) (v j) (v i) r hr (hsep i j hij)] at h
    have hs := h.const_mul (V^2)⁻¹
    convert hs using 1
    · funext n
      change D⁻¹ * (R n i j) = (V^2)⁻¹*(R n i j / G)
      dsimp only [D]
      field_simp [hG.ne',hV.ne'] <;> ring
    · change 𝓝 (physicalDipoleMatrix c v i j) =
        𝓝 ((V^2)⁻¹ * (V^2 * gaussPhysicalDipole (c i-c j) (v j) (v i)))
      congr 1
      simp only [physicalDipoleMatrix, hij, if_false]
      field_simp [hV.ne']
  have h := gaussOffDiagonal_bounds_from_regularization A _ (physicalDipoleMatrix_hermitian c v)
    L hL hQ (fun i => by simp [physicalDipoleMatrix]) hl
  exact ⟨h.1.trans_eq (by dsimp only [L,G,V]; ring),fun i =>
    (h.2 i).trans_eq (by dsimp only [L,G,V]; ring)⟩
theorem physicalDipole_bounds_R_cubed {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (c v : ι → GaussianE) (R d : ℝ) (hR : 0<R) (hv : ∀ i, ‖v i‖ ≤ d)
    (hsep : ∀ i j, i≠j → R ≤ ‖c i-c j‖) :
    let hJ := physicalDipoleMatrix_hermitian c v
    let s := Finset.univ.image hJ.eigenvalues
    let hs := Finset.univ_nonempty.image hJ.eigenvalues
    let C := (432*gaussNormalization/(gaussHalfMoment 1 0*volume.real (closedBall (0:GaussianE) 1)))*
        (d^2/R^3)
    s.max' hs-s.min' hs ≤ C ∧ (∀ i, |hJ.eigenvalues i| ≤ C/2) := by
  have hr : 0<R/3 := by positivity
  have h := physicalDipole_bounds_by_ball_volume c v (R/3) d hr hv
    (fun i j hij => (show 2*(R/3)<R by linarith).trans_le (hsep i j hij))
  suffices hC : 16*gaussNormalization*d^2/(gaussHalfMoment 1 0*volume.real (closedBall (0:GaussianE) (R/3))) =
      (432*gaussNormalization/(gaussHalfMoment 1 0*volume.real (closedBall (0:GaussianE) 1)))*(d^2/R^3) by
    simpa only [hC] using h
  rw [Measure.addHaar_real_closedBall' (volume : Measure GaussianE) 0 hr.le]
  rw [show Module.finrank ℝ GaussianE = 3 from finrank_euclideanSpace_fin]
  have hV : (volume : Measure GaussianE).real (closedBall (0:GaussianE) 1) ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne).ne'
  field_simp [hR.ne', hV, gaussHalfMoment_pos.ne'] <;> ring
#print axioms physicalDipole_bounds_by_ball_volume
#print axioms physicalDipole_bounds_R_cubed
end SignedTFIM
