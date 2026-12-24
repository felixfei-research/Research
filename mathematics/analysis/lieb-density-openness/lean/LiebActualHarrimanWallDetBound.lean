import LiebActualHarrimanACStrong

/-! Quantitative vanishing on a literal chamber wall: factor out the
common one-particle amplitudes and subtract the coinciding phase column.
This is a uniform estimate for the determinant, not pointwise enumeration
of configurations or an assumed trace theorem. -/
open Set Filter MeasureTheory Complex Matrix
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_harriman_phase_Lipschitz
    (a : ℝ→ℝ) (m b K : ℝ) (hK : 0≤K) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hRate : ∀ t,|(a t)^2/m|≤K) (s t : ℝ) :
    ‖harrimanPhase a m b t-harrimanPhase a m b s‖≤|2*Real.pi*b| *K*|t-s| := by
  let C := 2*Real.pi*b
  have hD (x : ℝ) := (((actual_harriman_CDF_derivative a m ha hI x).const_mul C).ofReal_comp.mul_const Complex.I).cexp
  have hHas (x : ℝ) : HasDerivAt (harrimanPhase a m b)
      (Complex.exp ((((C*harrimanCDF a m x : ℝ):ℂ)*Complex.I))*
      (((C*((a x)^2/m):ℝ):ℂ)*Complex.I)) x := by
    exact hD x
  have hBd (x : ℝ) : ‖deriv (harrimanPhase a m b) x‖≤|C| *K := by
    rw [(hHas x).deriv,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hRate x) (abs_nonneg _)
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _=>(hHas x).differentiableAt) (fun x _=>hBd x) (Set.mem_univ s) (Set.mem_univ t)
  simpa only [C,Real.norm_eq_abs] using h

theorem actual_phase_matrix_wall_det_bound {N : ℕ}
    (P : Fin N→ℝ→ℂ) (x : Fin N→ℝ) (i j : Fin N) (hij : i≠j)
    (L : ℝ) (hL : 0≤L) (hUnit : ∀ k t,‖P k t‖=1)
    (hLip : ∀ k s t,‖P k t-P k s‖≤L*|t-s|) :
    ‖(Matrix.of (fun k l=>P k (x l)) : Matrix (Fin N) (Fin N) ℂ).det‖≤
      (N.factorial:ℝ)*L*|x j-x i| := by
  classical
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun k l=>P k (x l))
  let U := A.updateCol j (fun k=>A k j-A k i)
  have hEq : A.updateCol j ((fun k=>A k j-A k i)+(fun k=>A k i))=A := by
    ext k l
    by_cases h:l=j
    · subst l
      simp
    · rw [Matrix.updateCol_ne h]
  have hDet := congrArg Matrix.det hEq
  rw [Matrix.det_updateCol_add,Matrix.det_updateCol_eq_zero hij,add_zero] at hDet
  change U.det=A.det at hDet
  change ‖A.det‖≤_
  rw [←hDet,Matrix.det_apply']
  let B := L*|x j-x i|
  have hAj (k : Fin N) : ‖U k j‖≤B := by
    unfold U
    rw [Matrix.updateCol_self]
    exact hLip k (x i) (x j)
  have hOther (k l : Fin N) (hl:l≠j) : ‖U k l‖=1 := by
    unfold U
    rw [Matrix.updateCol_ne hl]
    exact hUnit k (x l)
  have hTerm (σ : Equiv.Perm (Fin N)) :
      ‖((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ l : Fin N,U (σ l) l‖≤B := by
    have hSign : ‖((Equiv.Perm.sign σ : ℤ):ℂ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [norm_mul,hSign,one_mul,norm_prod,Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ j)]
    have hProd : (∏ l∈(Finset.univ : Finset (Fin N))\{j},‖U (σ l) l‖)=1 := by
      apply Finset.prod_eq_one
      intro l hl
      exact hOther (σ l) l (by simpa using (Finset.mem_sdiff.mp hl).2)
    rw [hProd,mul_one]
    exact hAj (σ j)
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin N),‖((Equiv.Perm.sign σ : ℤ):ℂ)*∏ l : Fin N,U (σ l) l‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N),B := Finset.sum_le_sum (fun σ _=>hTerm σ)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul,B,mul_assoc]

theorem actual_harriman_phase_wall_det_bound
    (a : ℝ→ℝ) (m K : ℝ) (hK : 0≤K) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (hRate : ∀ t,|(a t)^2/m|≤K)
    (N : ℕ) (x : Fin (N+1)→ℝ) (i j : Fin (N+1)) (hij : i≠j) :
    ‖(Matrix.of (fun k l=>harrimanPhase a m ((k:ℕ)-(N:ℝ)/2) (x l)) :
      Matrix (Fin (N+1)) (Fin (N+1)) ℂ).det‖≤
      ((N+1).factorial:ℝ)*(2*Real.pi*(N+1)*K)*|x j-x i| := by
  let L := 2*Real.pi*(N+1)*K
  refine actual_phase_matrix_wall_det_bound (fun k : Fin (N+1)=>harrimanPhase a m ((k:ℕ)-(N:ℝ)/2))
    x i j hij L (by unfold L; positivity) (fun k t=>Complex.norm_exp_ofReal_mul_I _) ?_
  intro k s t
  have hb : |((k:ℕ):ℝ)-(N:ℝ)/2|≤N+1 := by
    have hk : ((k:ℕ):ℝ)≤N := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
    have hk0 : 0≤((k:ℕ):ℝ) := by positivity
    have hN : 0≤(N:ℝ) := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have h := actual_harriman_phase_Lipschitz a m ((k:ℕ)-(N:ℝ)/2) K hK ha hI hRate s t
  apply h.trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hK) (abs_nonneg _)

#print axioms actual_harriman_phase_Lipschitz
#print axioms actual_phase_matrix_wall_det_bound
#print axioms actual_harriman_phase_wall_det_bound
end
end LiebFiniteSpinSewing
