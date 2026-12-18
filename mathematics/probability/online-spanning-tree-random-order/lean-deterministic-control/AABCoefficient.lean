import AABMain
open Set Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

inductive Expr (ι : Type*)
  | constant : ℚ → Expr ι
  | coord : ι → Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  deriving Inhabited

def Expr.eval {ι : Type*} (p : Expr ι) (z : ι → ℝ) : ℝ :=
  match p with
  | .constant c => c
  | .coord i => z i
  | .add f g => f.eval z + g.eval z
  | .mul f g => f.eval z * g.eval z

def Expr.size {ι : Type*} (R : ℝ≥0) (p : Expr ι) : ℝ≥0 :=
  match p with
  | .constant c => ⟨|(c:ℝ)|,abs_nonneg _⟩
  | .coord _ => R
  | .add f g => f.size R + g.size R
  | .mul f g => f.size R * g.size R

def Expr.lip {ι : Type*} (R : ℝ≥0) (p : Expr ι) : ℝ≥0 :=
  match p with
  | .constant _ => 0
  | .coord _ => 1
  | .add f g => f.lip R + g.lip R
  | .mul f g => f.lip R * g.size R + f.size R * g.lip R

theorem Expr.eval_le_size {ι : Type*} (R : ℝ≥0) (p : Expr ι) (z : ι → ℝ)
    (hz : ∀ i, |z i| ≤ R) : |p.eval z| ≤ p.size R := by
  induction p with
  | constant => rfl
  | coord i => exact hz i
  | add p q hp hq => exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    exact (abs_mul _ _).trans_le (mul_le_mul hp hq (abs_nonneg _) (p.size R).coe_nonneg)

theorem Expr.eval_diff_le_lip {ι : Type*} (R : ℝ≥0) (p : Expr ι) (z w : ι → ℝ)
    (hz : ∀ i, |z i| ≤ R) (hw : ∀ i, |w i| ≤ R) (d : ℝ) (hd : 0 ≤ d)
    (hzw : ∀ i, |z i-w i| ≤ d) : |p.eval z-p.eval w| ≤ (p.lip R:ℝ)*d := by
  induction p with
  | constant => simp [Expr.eval,Expr.lip]
  | coord i => simpa [Expr.eval,Expr.lip] using hzw i
  | add p q hp hq =>
    simp only [Expr.eval,Expr.lip,NNReal.coe_add]
    rw [show p.eval z+q.eval z-(p.eval w+q.eval w) =
      (p.eval z-p.eval w)+(q.eval z-q.eval w) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [Expr.eval,Expr.lip,NNReal.coe_add,NNReal.coe_mul]
    rw [show p.eval z*q.eval z-p.eval w*q.eval w =
      (p.eval z-p.eval w)*q.eval z+p.eval w*(q.eval z-q.eval w) by ring,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul hp (q.eval_le_size R z hz) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [abs_mul]
      exact (mul_le_mul (p.eval_le_size R w hw) hq (abs_nonneg _) (by positivity)).trans_eq (by ring)

def Expr.listSum {ι : Type*} (ps : List (Expr ι)) : Expr ι :=
  ps.foldr Expr.add (.constant 0)

theorem Expr.eval_listSum {ι : Type*} (ps : List (Expr ι)) (z : ι → ℝ) :
    (Expr.listSum ps).eval z = (ps.map (fun p => p.eval z)).sum := by
  induction ps with
  | nil => simp [Expr.listSum,Expr.eval]
  | cons p ps ih => simp [Expr.listSum,Expr.eval] at ih ⊢; rw [ih]

#print axioms Expr.eval_diff_le_lip
end OnlineTreeControl
