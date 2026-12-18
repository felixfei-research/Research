import TFIMSharpRateBridge
import TFIMCycleCoercivity
import TFIMActualSpinCovariance
import TFIMPauliTransfer

namespace SignedTFIM
open scoped Matrix BigOperators Topology
open Filter

noncomputable def interactionMin {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) : ℝ :=
  (Finset.univ.image hJ.eigenvalues).min' (Finset.univ_nonempty.image _)

theorem shiftedInteraction_positive_and_inv_lower {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
    let W := interactionWidth J hJ+ε
    0 < W ∧ Q.PosDef ∧ ∃ P : Matrix N N ℝ, P*Q=1 ∧ Q*P=1 ∧
      (P-W⁻¹ • (1 : Matrix N N ℝ)).PosSemidef := by
  classical
  let α := interactionMin J hJ
  let β := (Finset.univ.image hJ.eigenvalues).max' (Finset.univ_nonempty.image _)
  let W := interactionWidth J hJ+ε
  let q := fun i => hJ.eigenvalues i-α+ε
  have hlo (i : N) : α ≤ hJ.eigenvalues i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hhi (i : N) : hJ.eigenvalues i ≤ β :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hW : W=β-α+ε := rfl
  have hq (i) : 0 < q i := by dsimp [q]; linarith [hlo i]
  have hqW (i) : q i ≤ W := by rw [hW]; dsimp [q]; linarith [hhi i]
  have hW0 : 0 < W := (hq (Classical.choice ‹Nonempty N›)).trans_le (hqW _)
  let U : Matrix N N ℝ := hJ.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hJ.eigenvectorUnitary.property
  have hU' : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hJ.eigenvectorUnitary.property
  let Q := J+(ε-α) • (1 : Matrix N N ℝ)
  have hEig : J=orthogonalConj U (Matrix.diagonal hJ.eigenvalues) := by
    simpa [orthogonalConj,U,Matrix.star_eq_conjTranspose] using hJ.spectral_theorem
  have hI (c : ℝ) : c • (1 : Matrix N N ℝ)=orthogonalConj U (Matrix.diagonal fun _ => c) := by
    unfold orthogonalConj
    rw [← Matrix.smul_one_eq_diagonal,Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_one,hU']
  have hQ : Q=orthogonalConj U (Matrix.diagonal q) := by
    dsimp only [Q]
    calc
      _ = orthogonalConj U (Matrix.diagonal hJ.eigenvalues)+orthogonalConj U (Matrix.diagonal fun _ => ε-α) :=
        congrArg₂ (·+·) hEig (hI _)
      _ = _ := by
        unfold orthogonalConj
        rw [← add_mul,← mul_add,Matrix.diagonal_add]
        have hd : (fun i => hJ.eigenvalues i+(ε-α)) = q := by
          funext i; dsimp [q]; ring
        exact congrArg (fun f => U * Matrix.diagonal f * Uᴴ) hd
  have hQpd : Q.PosDef := by
    rw [hQ]
    exact (Matrix.posDef_diagonal_iff.mpr hq).mul_mul_conjTranspose_same
      (by intro x y hx; have hh := congrArg (fun z => z ᵥ* Uᴴ) hx; simpa only [Matrix.vecMul_vecMul,hU',Matrix.vecMul_one] using hh)
  let P := orthogonalConj U (Matrix.diagonal fun i => (q i)⁻¹)
  have hPQ : P*Q=1 := by
    rw [hQ,show P=orthogonalConj U (Matrix.diagonal fun i => (q i)⁻¹) by rfl,
      orthogonalConj_mul _ _ _ hU,Matrix.diagonal_mul_diagonal]
    have H : (fun i => (q i)⁻¹*q i)=(fun _ : N => 1) := by
      funext i
      exact inv_mul_cancel₀ (hq i).ne'
    rw [H,Matrix.diagonal_one]
    rw [orthogonalConj,Matrix.mul_one,hU']
  have hQP : Q*P=1 := by
    rw [hQ,show P=orthogonalConj U (Matrix.diagonal fun i => (q i)⁻¹) by rfl,
      orthogonalConj_mul _ _ _ hU,Matrix.diagonal_mul_diagonal]
    have H : (fun i => q i*(q i)⁻¹)=(fun _ : N => 1) := by
      funext i
      exact mul_inv_cancel₀ (hq i).ne'
    rw [H,Matrix.diagonal_one]
    rw [orthogonalConj,Matrix.mul_one,hU']
  have hP : (P-W⁻¹ • (1 : Matrix N N ℝ)).PosSemidef := by
    rw [hI]
    unfold P orthogonalConj
    rw [← sub_mul,← mul_sub,Matrix.diagonal_sub]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr
      (inv_le_inv₀ hW0 (hq i) |>.mpr (hqW i)))).mul_mul_conjTranspose_same U
  exact ⟨hW0,hQpd,P,hPQ,hQP,hP⟩

theorem spatialAction_add_scalar_diagonal {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h : N → ℝ) (a : ℝ) (x : N → Bool) :
    spatialAction (J+a • (1 : Matrix N N ℝ)) h x =
      spatialAction J h x+(Fintype.card N : ℝ)*a/2 := by
  classical
  unfold spatialAction
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib]
  have H (i : N) : (∑ j, a*(1 : Matrix N N ℝ) i j*spinZ x i*spinZ x j)=a := by
    rw [Finset.sum_eq_single i]
    · simp [spinZ]; split <;> ring
    · intro j hj hne
      simp [Matrix.one_apply_ne hne.symm]
    · simp
  simp_rw [H]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring


theorem quadratic_eq_dotProduct {N : Type*} [Fintype N]
    (A : Matrix N N ℝ) (x : N → ℝ) :
    quadratic A x = x ⬝ᵥ (A *ᵥ x) := by
  simp only [quadratic,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem quadratic_psd_shift_lower {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix N N ℝ) (c : ℝ) (hP : (P-c • (1 : Matrix N N ℝ)).PosSemidef) (x : N → ℝ) :
    c*(∑ i, (x i)^2) ≤ quadratic P x := by
  have hn := hP.2 x
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at hn
  rw [quadratic_eq_dotProduct]
  simpa [dotProduct,pow_two] using sub_nonneg.mp hn

theorem sameTime_psd_shift_lower {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (c : ℝ)
    (hP : (P-c • (1 : Matrix N N ℝ)).PosSemidef) (x : N × ZMod M → ℝ) :
    c*(∑ i, (x i)^2) ≤ quadratic (sameTimeOperator P) x := by
  classical
  have h1 : quadratic (sameTimeOperator P) x =
    ∑ k : ZMod M, quadratic P (fun i => x (i,k)) := by
    unfold quadratic
    simp only [Fintype.sum_prod_type,sameTimeOperator,Prod.fst,Prod.snd]
    have H (i j : N) (k : ZMod M) :
        (∑ l : ZMod M, x (i,k)*(if k=l then P i j else 0)*x (j,l)) =
          x (i,k)*P i j*x (j,k) := by simp [mul_ite,ite_mul]
    simp only [H]
    exact Finset.sum_comm
  have h2 : (∑ i, (x i)^2) = ∑ k : ZMod M, ∑ i : N, (x (i,k))^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1,h2,Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => quadratic_psd_shift_lower P c hP _)


theorem interactionWidth_nonneg {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) : 0 ≤ interactionWidth J hJ :=
  sub_nonneg.mpr (Finset.min'_le_max' _ _)

theorem leastField_le {N : Type*} [Fintype N] [Nonempty N] (B : N → ℝ) (i : N) :
    leastField B ≤ B i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem actualTFIM_hessian_rate {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B) :
    ∃ ε > 0, ∃ c > 0, ∃ P : Matrix N N ℝ,
      let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
      Q.PosDef ∧ P*Q=1 ∧ Q*P=1 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : ℕ) [NeZero M] (f : N → ZMod M → ℝ) (l : ZMod M)
        (x : (N × ZMod M) → ℝ),
        c*(∑ a, (x a)^2) ≤ quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2)
          (sameTimeOperator P-blockCovariance δ
            (fun i => cycleSpinCovariance (trotterTimeCoupling (B i*δ)) (f i)))) x := by
  let η := leastField B
  let w := interactionWidth J hJ
  have hw0 : 0 ≤ w := interactionWidth_nonneg J hJ
  have hη : 0 < η := hw0.trans_lt hw
  have hηw : 0 < η-w := sub_pos.mpr hw
  have hsq := Real.sq_sqrt (mul_nonneg hη.le hηw.le)
  have hspos := Real.sqrt_pos.mpr (mul_pos hη hηw)
  change γ < 2*Real.sqrt (η*(η-w)) at hg
  have Δpos : 0 < η*(η-w)-γ^2/4 := by
    nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < 2*Real.sqrt (η*(η-w))+γ by linarith)]
  let ε := (η*(η-w)-γ^2/4)/(2*η)
  have hε : 0 < ε := div_pos Δpos (by positivity)
  have hεeq : η*ε=(η*(η-w)-γ^2/4)/2 := by dsimp [ε]; field_simp
  have hW : w+ε < η := by
    by_contra h
    have hp := mul_le_mul_of_nonneg_left (not_lt.mp h) hη.le
    nlinarith [sq_nonneg γ,mul_pos hη hηw]
  have hγ' : γ < 2*Real.sqrt (η*(η-(w+ε))) := by
    have hroot := Real.sq_sqrt (mul_nonneg hη.le (sub_pos.mpr hW).le)
    by_contra h
    have hh := mul_nonneg (sub_nonneg.mpr (not_lt.mp h))
      (show 0 ≤ γ+2*Real.sqrt (η*(η-(w+ε))) by positivity)
    nlinarith
  obtain ⟨hWpos,hQ,P,hPQ,hQP,hP⟩ := shiftedInteraction_positive_and_inv_lower J hJ ε hε
  obtain ⟨c,hc,hm⟩ := actualCycleWeightedHessian_margin η (w+ε) γ hWpos hW hγ hγ'
  refine ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,?_⟩
  filter_upwards [hm] with δ hd
  intro M _ f l x
  exact hd N M P B (leastField_le B) f l x (sameTime_psd_shift_lower P _ hP x)

#print axioms actualTFIM_hessian_rate
#print axioms sameTime_psd_shift_lower
#print axioms shiftedInteraction_positive_and_inv_lower
#print axioms spatialAction_add_scalar_diagonal
end SignedTFIM
