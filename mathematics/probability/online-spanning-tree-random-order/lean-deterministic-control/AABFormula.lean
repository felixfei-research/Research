import AABCoefficient
open Set Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

abbrev Variable (K : ℕ) := Fin K ⊕ (Fin K × Fin K ⊕ Fin K)

def assignment {K : ℕ} (p : State K × Rates K) : Variable K → ℝ :=
  Sum.elim p.1 p.2

def Expr.finSum {ι : Type*} {n : ℕ} (f : Fin n → Expr ι) : Expr ι :=
  Expr.listSum (List.ofFn f)

theorem Expr.eval_finSum {ι : Type*} {n : ℕ} (f : Fin n → Expr ι) (z : ι → ℝ) :
    (Expr.finSum f).eval z = ∑ i, (f i).eval z := by
  simp only [Expr.finSum, Expr.eval_listSum, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

def weightedExpr {K : ℕ} (i : Fin K) : Expr (Variable K) :=
  .mul (.constant (i.val+1:ℕ)) (.coord (.inl i))

def pairExpr {K : ℕ} (i j : Fin K) : Expr (Variable K) :=
  if i=j then .mul (.constant (1/2)) (.mul (weightedExpr i) (weightedExpr i))
  else if i<j then .mul (weightedExpr i) (weightedExpr j) else .constant 0

def giantExpr {K : ℕ} (i : Fin K) : Expr (Variable K) :=
  .mul (.add (.constant 1) (.mul (.constant (-1)) (Expr.finSum weightedExpr))) (weightedExpr i)

def jumpRat {K : ℕ} (i j k : Fin K) : ℚ := ratSmallJump i j k

def driftExpr {K : ℕ} (k : Fin K) : Expr (Variable K) :=
  .add (Expr.finSum fun i : Fin K => Expr.finSum fun j : Fin K =>
      .mul (.constant (jumpRat i j k)) (.mul (pairExpr i j) (.coord (.inr (.inl (i,j))))))
    (Expr.finSum fun i : Fin K =>
      .mul (.constant (-ratAtom i k)) (.mul (giantExpr i) (.coord (.inr (.inr i)))))

def runningExpr (K : ℕ) : Expr (Variable K) :=
  .add (Expr.finSum fun i : Fin K => Expr.finSum fun j : Fin K =>
      .mul (.constant (1/2)) (.mul (pairExpr i j)
        (.mul (.coord (.inr (.inl (i,j)))) (.coord (.inr (.inl (i,j)))))))
    (Expr.finSum fun i : Fin K =>
      .mul (.constant (1/2)) (.mul (giantExpr i)
        (.mul (.coord (.inr (.inr i))) (.coord (.inr (.inr i))))))

theorem eval_weightedExpr {K : ℕ} (p : State K × Rates K) (i : Fin K) :
    (weightedExpr i).eval (assignment p) = ((i.val+1:ℕ):ℝ) * p.1 i := by
  simp [weightedExpr,Expr.eval,assignment]

theorem eval_pairExpr {K : ℕ} (p : State K × Rates K) (i j : Fin K) :
    (pairExpr i j).eval (assignment p) = pairRate p.1 i j := by
  unfold pairExpr pairRate
  by_cases h : i=j
  · simp only [h, if_true, Expr.eval, eval_weightedExpr]
    push_cast
    ring
  · simp only [h, if_false]
    split <;> simp [Expr.eval,eval_weightedExpr] <;> ring

theorem eval_giantExpr {K : ℕ} (p : State K × Rates K) (i : Fin K) :
    (giantExpr i).eval (assignment p) = giantRate p.1 i := by
  unfold giantExpr giantRate giantMass smallMass
  simp only [Expr.eval,Expr.eval_finSum,eval_weightedExpr,Rat.cast_one,Rat.cast_neg]
  ring

theorem eval_pairExpr' {K : ℕ} (z : State K) (u : Rates K) (i j : Fin K) :
    (pairExpr i j).eval (Sum.elim z u) = pairRate z i j := eval_pairExpr (z,u) i j

theorem eval_giantExpr' {K : ℕ} (z : State K) (u : Rates K) (i : Fin K) :
    (giantExpr i).eval (Sum.elim z u) = giantRate z i := eval_giantExpr (z,u) i

theorem eval_driftExpr {K : ℕ} (p : State K × Rates K) (k : Fin K) :
    (driftExpr k).eval (assignment p) = dynamics p.1 p.2 k := by
  unfold driftExpr dynamics drift qOf gOf giantJump jumpRat
  simp only [Expr.eval,Expr.eval_finSum,eval_giantExpr',eval_pairExpr',assignment,Sum.elim_inr,
    Rat.cast_neg,ratAtom_cast,ratSmallJump_cast]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem eval_runningExpr {K : ℕ} (p : State K × Rates K) :
    (runningExpr K).eval (assignment p) = running p.1 p.2 := by
  unfold runningExpr running qOf gOf
  simp only [Expr.eval,Expr.eval_finSum,eval_giantExpr',eval_pairExpr',assignment,Sum.elim_inr]
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms eval_driftExpr
#print axioms eval_runningExpr
end OnlineTreeControl
