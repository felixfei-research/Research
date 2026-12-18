import TFIMGaussianTraceBridge
namespace SignedTFIM
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]

def fullArcStates {n : ℕ} (a b : S) (s : Fin n → S) : Fin (n+1+1) → S :=
  Fin.cons a (Fin.snoc s b)

theorem fullArcStates_succ {n : ℕ} (a b : S) (s : Fin (n+1) → S)
    (k : Fin (n+2)) :
    fullArcStates a b s k.succ = fullArcStates (s 0) b (fun j => s j.succ) k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [fullArcStates, Fin.cons_succ, Fin.cons_zero]
    exact @Fin.snoc_castSucc (n+1) (fun _ => S) b s (0 : Fin (n+1))
  · simp only [fullArcStates, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have H : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      rw [H, Fin.snoc_last, Fin.snoc_last]
    · have H : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [H, Fin.snoc_castSucc, Fin.snoc_castSucc]

def cutCycleStates (n m : ℕ) (k : ZMod ((n+1)+(m+1))) :
    (ZMod ((n+1)+(m+1)) → S) ≃
      (S × (Fin n → S)) × (S × (Fin m → S)) :=
  (Equiv.arrowCongr (cycleCutIndex n m k).symm (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => S)).symm
        (Fin.consEquiv (fun _ : Fin (m+1) => S)).symm))

theorem cutCycleStates_endpoints (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → S) :
    (cutCycleStates n m k s).1.1 = s k ∧ (cutCycleStates n m k s).2.1 = s (k+(n+1:ℕ)) := by
  change s (cycleCutIndex n m k (Sum.inl (0 : Fin (n+1)))) = _ ∧
    s (cycleCutIndex n m k (Sum.inr (0 : Fin (m+1)))) = _
  simp [cycleCutIndex_left, cycleCutIndex_right]

theorem cutCycleStates_interiors (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → S) :
    (∀ j : Fin n, (cutCycleStates n m k s).1.2 j = s (k+(j.val+1:ℕ))) ∧
    (∀ j : Fin m, (cutCycleStates n m k s).2.2 j = s (k+(n+1+(j.val+1):ℕ))) := by
  constructor
  · intro j
    change s (cycleCutIndex n m k (Sum.inl j.succ)) = _
    rw [cycleCutIndex_left]
    rfl
  · intro j
    change s (cycleCutIndex n m k (Sum.inr j.succ)) = _
    rw [cycleCutIndex_right]
    rfl

theorem cutCycleStates_leftFull (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → S) (j : Fin (n+2)) :
    let w := cutCycleStates n m k s
    fullArcStates w.1.1 w.2.1 w.1.2 j = s (k+j.val) := by
  let w := cutCycleStates n m k s
  have hend := cutCycleStates_endpoints n m k s
  have hi := (cutCycleStates_interiors n m k s).1
  change fullArcStates w.1.1 w.2.1 w.1.2 j = _
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [fullArcStates, w] using hend.1
  · simp only [fullArcStates, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w] using hend.2
    · simpa [w] using hi j

theorem cutCycleStates_rightFull (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → S) (j : Fin (m+2)) :
    let w := cutCycleStates n m k s
    fullArcStates w.2.1 w.1.1 w.2.2 j = s (k+(n+1+j.val:ℕ)) := by
  let w := cutCycleStates n m k s
  have hend := cutCycleStates_endpoints n m k s
  have hi := (cutCycleStates_interiors n m k s).2
  change fullArcStates w.2.1 w.1.1 w.2.2 j = _
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [fullArcStates, w] using hend.2
  · simp only [fullArcStates, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      change w.1.1 = s (k + ((n+1)+(m+1):ℕ))
      rw [ZMod.natCast_self, add_zero]
      exact hend.1
    · simpa [w] using hi j

def pathMatrixWeight {n : ℕ} (A : Matrix S S ℝ) (a b : S) (u : Fin n → S) : ℝ :=
  ∏ i : Fin (n+1), A (fullArcStates a b u i.castSucc) (fullArcStates a b u i.succ)

theorem matrix_pow_eq_paths (A : Matrix S S ℝ) (n : ℕ) (a b : S) :
    (A^(n+1)) a b = ∑ u : Fin n → S, pathMatrixWeight A a b u := by
  induction n generalizing a with
  | zero =>
    simp [pathMatrixWeight,fullArcStates]
    rw [show (0 : Fin 1) = Fin.last 0 by rfl,Fin.snoc_last]
  | succ n ih =>
    rw [show n+1+1 = 1+(n+1) by omega,pow_add,pow_one,Matrix.mul_apply]
    simp_rw [ih]
    let e : (Fin (n+1) → S) ≃ S × (Fin n → S) :=
      (Fin.consEquiv (fun _ : Fin (n+1) => S)).symm
    have hEq := Fintype.sum_equiv e (pathMatrixWeight A a b)
      (fun p => A a p.1 * pathMatrixWeight A p.1 b p.2) (fun u => by
        change pathMatrixWeight A a b u = A a (u 0)*pathMatrixWeight A (u 0) b (fun i => u i.succ)
        unfold pathMatrixWeight
        rw [Fin.prod_univ_succ]
        have hcast (i : Fin (n+1)) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
        simp_rw [hcast,fullArcStates_succ]
        have h0 : (0 : Fin (n+2)).castSucc = 0 := Fin.ext rfl
        simp only [h0,fullArcStates,Fin.cons_zero,Fin.cons_succ,Fin.snoc_castSucc])
    rw [hEq, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]

#print axioms matrix_pow_eq_paths

noncomputable def cyclicMatrixWeight (A : Matrix S S ℝ) {M : ℕ} [NeZero M] (x : ZMod M → S) : ℝ :=
  ∏ j : ZMod M, A (x j) (x (j+1))

theorem cyclicMatrixWeight_cut (A : Matrix S S ℝ) (n m : ℕ) (k : ZMod ((n+1)+(m+1)))
    (s : ZMod ((n+1)+(m+1)) → S) :
    let w := cutCycleStates n m k s
    cyclicMatrixWeight A s =
      pathMatrixWeight A w.1.1 w.2.1 w.1.2 * pathMatrixWeight A w.2.1 w.1.1 w.2.2 := by
  let w := cutCycleStates n m k s
  let z := fun j : ZMod ((n+1)+(m+1)) => A (s j) (s (j+1))
  have hEq := Fintype.prod_equiv (cycleCutIndex n m k) (fun j => z (cycleCutIndex n m k j)) z
    (fun _ => rfl)
  change (∏ j, z j) = _
  rw [← hEq,Fintype.prod_sum_type]
  unfold z pathMatrixWeight
  simp only [cycleCutIndex_left,cycleCutIndex_right]
  simp_rw [cutCycleStates_leftFull,cutCycleStates_rightFull]
  simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]

theorem trace_mul_diagonal_cut (A : Matrix S S ℝ) (n m : ℕ) (F G : S → ℝ) :
    (A^(n+1)*Matrix.diagonal F*A^(m+1)*Matrix.diagonal G).trace =
      ∑ s : ZMod ((n+1)+(m+1)) → S, cyclicMatrixWeight A s * (F (s (n+1:ℕ))*G (s 0)) := by
  let e := cutCycleStates (S := S) n m 0
  let q := fun s : ZMod ((n+1)+(m+1)) → S => cyclicMatrixWeight A s * (F (s (n+1:ℕ))*G (s 0))
  let p := fun w : (S × (Fin n → S)) × (S × (Fin m → S)) =>
    pathMatrixWeight A w.1.1 w.2.1 w.1.2 * pathMatrixWeight A w.2.1 w.1.1 w.2.2 *
      (F w.2.1*G w.1.1)
  have hEq (s : ZMod ((n+1)+(m+1)) → S) : q s = p (e s) := by
    have he := cutCycleStates_endpoints n m 0 s
    have hW := cyclicMatrixWeight_cut A n m 0 s
    simpa only [q,p,e,he.1,he.2,zero_add] using congrArg (fun w => w*(F (s (n+1:ℕ))*G (s 0))) hW
  change _ = ∑ s, q s
  rw [Fintype.sum_equiv e q p hEq]
  have hD (a : S) :
      (A^(n+1)*Matrix.diagonal F*A^(m+1)*Matrix.diagonal G) a a =
        (∑ b : S, (A^(n+1)) a b*F b*(A^(m+1)) b a)*G a := by
    rw [Matrix.mul_diagonal,Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.mul_diagonal]
  simp only [Matrix.trace,Matrix.diag,hD,matrix_pow_eq_paths]
  simp only [Fintype.sum_prod_type]
  have hSwitch :
      (∑ a : S, ∑ u : Fin n → S, ∑ b : S, ∑ v : Fin m → S,
        pathMatrixWeight A a b u * pathMatrixWeight A b a v * (F b*G a)) =
      ∑ a : S, ∑ b : S, ∑ u : Fin n → S, ∑ v : Fin m → S,
        pathMatrixWeight A a b u * pathMatrixWeight A b a v * (F b*G a) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  change _ = ∑ a : S, ∑ u : Fin n → S, ∑ b : S, ∑ v : Fin m → S,
        pathMatrixWeight A a b u * pathMatrixWeight A b a v * (F b*G a)
  rw [hSwitch]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

#print axioms trace_mul_diagonal_cut
end SignedTFIM
