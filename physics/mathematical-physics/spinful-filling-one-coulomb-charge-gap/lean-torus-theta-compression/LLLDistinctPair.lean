import LLLOriginalFourierForm
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem tensorSlot_conjTranspose {I O : Type*} [Fintype I] [DecidableEq I] [DecidableEq O]
    (A : Matrix O O ℂ) (i : I) : (tensorSlot A i).conjTranspose = tensorSlot A.conjTranspose i := by
  unfold tensorSlot
  rw [tensorFamily_conjTranspose]
  congr 1
  funext j
  by_cases h : j=i <;> simp [h,Matrix.conjTranspose_one]

theorem tensorSlot_adjoint_mul_self {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A : Matrix O O ℂ) (hA : A.conjTranspose*A=1) (i : I) :
    (tensorSlot A i).conjTranspose*tensorSlot A i = 1 := by
  rw [tensorSlot_conjTranspose]
  unfold tensorSlot
  rw [tensorFamily_mul]
  convert (tensorFamily_one (I:=I) (O:=O)) using 2
  funext j
  by_cases h : j=i <;> simp [h,hA]

/-- In the actual tensor-lift convention, subtracting the one-body self
term from the squared density leaves exactly the ordered distinct slots. -/
theorem square_density_sub_self_eq_distinct_slots {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A : Matrix O O ℂ) (hA : A.conjTranspose*A=1) :
    (liftMatrix (I:=I) A).conjTranspose*liftMatrix A -
      (Fintype.card I : ℂ) • (1 : Matrix (I→O) (I→O) ℂ) =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, (tensorSlot A i).conjTranspose * tensorSlot A j := by
  classical
  have H (i : I) :
      (∑ j : I, (tensorSlot A i).conjTranspose * tensorSlot A j) =
        (∑ j ∈ Finset.univ.erase i, (tensorSlot A i).conjTranspose * tensorSlot A j) + 1 := by
    have E := Finset.sum_erase_add (Finset.univ : Finset I)
      (fun j => (tensorSlot A i).conjTranspose * tensorSlot A j) (Finset.mem_univ i)
    simpa only [tensorSlot_adjoint_mul_self A hA i] using E.symm
  unfold liftMatrix
  simp_rw [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,H,Finset.sum_add_distrib]
  simp [Nat.cast_smul_eq_nsmul]

theorem physicalWeyl_is_unitary {m : ℕ} (a : ℝ) (q : ℤ × ℤ) :
    (physicalWeylMode (M:=m+1) a q).conjTranspose * physicalWeylMode (M:=m+1) a q = 1 := by
  let c := midpointAliasPhase a q.1 q.2
  let W := magneticWeyl (n:=m) (q.1:ZMod (m+1)) (q.2:ZMod (m+1))
  have h : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,show ‖c‖=1 from midpointAliasPhase_norm _ _ _]
    norm_num
  have HW : W.conjTranspose*W=1 := magneticWeyl_left_unitary _ _
  unfold physicalWeylMode
  rw [residueWeyl_fin]
  change (c • W).conjTranspose * (c • W) = _
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,HW,smul_smul]
  change ((starRingEnd ℂ) c*c) • _ = _
  rw [h,one_smul]

theorem physical_density_distinct_slots {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (q : ℤ × ℤ) :
    let A := spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q)
    (liftMatrix (I:=I) A).conjTranspose*liftMatrix A -
      (Fintype.card I : ℂ) • (1 : Matrix (I→spinOrb m) (I→spinOrb m) ℂ) =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, (tensorSlot A i).conjTranspose*tensorSlot A j := by
  intro A
  exact square_density_sub_self_eq_distinct_slots A
    (spinMatrix_unitary _ (physicalWeyl_is_unitary a q))

def distinctPairMode {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (q : ℤ × ℤ) :
    Matrix (I → spinOrb m) (I → spinOrb m) ℂ :=
  let A := spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q)
  ∑ i : I, ∑ j ∈ Finset.univ.erase i, (tensorSlot A i).conjTranspose*tensorSlot A j

theorem distinct_pair_mode_expectation {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (q : ℤ × ℤ) (ψ : (I → spinOrb m) → ℂ) :
    finitePair ψ ((distinctPairMode a q).mulVec ψ) =
      (((∑ x, ‖physicalDensityMode a q ψ x‖^2) - (Fintype.card I:ℝ)*(∑ x, ‖ψ x‖^2) : ℝ):ℂ) := by
  let A := spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q)
  let D := liftMatrix (I:=I) A
  have H := physical_density_distinct_slots (m:=m) (I:=I) a q
  change D.conjTranspose*D-(Fintype.card I:ℂ) • 1 = distinctPairMode a q at H
  rw [← H, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,Matrix.one_mulVec]
  have HP (f g h : (I → spinOrb m) → ℂ) :
      finitePair f (g-h) = finitePair f g - finitePair f h := by
    simp [finitePair, mul_sub,Finset.sum_sub_distrib]
  have HS (c : ℂ) (f g : (I → spinOrb m) → ℂ) :
      finitePair f (c • g) = c * finitePair f g := by
    unfold finitePair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_left_comm]
  rw [HP,HS,← mulVec_finitePair,finitePair_self,finitePair_self]
  have hD : D.mulVec ψ = physicalDensityMode a q ψ := by
    funext x
    exact liftMatrix_mulVec A ψ x
  rw [hD]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
theorem physical_fourier_pair_eq_distinct_expectations {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {a : ℝ} (ha : 0<a) (ψ : (I → spinOrb m) → ℂ) :
    physicalPairFourierEnergy a ψ =
      (∑' q : ℤ × ℤ, if q=0 then 0 else coulombWeight (physicalRadius a q) *
        (finitePair ψ ((distinctPairMode a q).mulVec ψ)).re) /
        (4*Real.pi*((m:ℝ)+1)) := by
  classical
  let w := fun q : ℤ × ℤ => coulombWeight (physicalRadius a q)
  let H := fun x (q : ℤ × ℤ) => if q=0 then 0 else
    w q * (‖physicalDensityMode a q ψ x‖^2 - (Fintype.card I:ℝ)*‖ψ x‖^2)
  have Hsum (x : I → spinOrb m) : Summable (H x) := by
    let R := (∑ b : Fin (m+1) × Fin (m+1), ‖spinDensityMode b ψ x‖^2) +
      (Fintype.card I:ℝ)*‖ψ x‖^2
    have hw := coulomb_lattice_summability ha
    have hw0 (q) : 0≤w q := by dsimp [w,coulombWeight,physicalRadius]; positivity
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (hw.mul_right R)
    by_cases h : q=0
    · simp [H,h]
      exact mul_nonneg (hw0 0) (by dsimp [R]; positivity)
    · simp only [H,h,if_false,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw0 q)]
      apply mul_le_mul_of_nonneg_left _ (hw0 q)
      refine (abs_sub _ _).trans ?_
      rw [physicalDensityMode_norm,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
      apply add_le_add_right
      exact Finset.single_le_sum (f := fun b : Fin (m+1) × Fin (m+1) => ‖spinDensityMode b ψ x‖^2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ (classOfMode (m+1) q))
  unfold physicalPairFourierEnergy physicalPairFourierPoint
  change (∑ x, (∑' q, H x q)/(4*Real.pi*((m:ℝ)+1))) = _
  rw [← Finset.sum_div,← tsum_finsetSum (fun x _ => Hsum x)]
  congr 1
  apply tsum_congr
  intro q
  by_cases hq : q=0
  · simp [H,hq]
  · simp only [H,hq,if_false,← Finset.mul_sum,Finset.sum_sub_distrib,distinct_pair_mode_expectation,
      Complex.ofReal_re]
    rfl

#print axioms physical_fourier_pair_eq_distinct_expectations
#print axioms distinct_pair_mode_expectation
#print axioms physical_density_distinct_slots
end
end LLLCharge
