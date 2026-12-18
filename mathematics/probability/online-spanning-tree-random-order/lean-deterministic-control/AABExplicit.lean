import AABFormula
open Set Finset
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

def Expr.ratSize {ι : Type*} (R : ℚ) (p : Expr ι) : ℚ :=
  match p with
  | .constant c => |c|
  | .coord _ => R
  | .add f g => f.ratSize R + g.ratSize R
  | .mul f g => f.ratSize R * g.ratSize R

def Expr.ratLip {ι : Type*} (R : ℚ) (p : Expr ι) : ℚ :=
  match p with
  | .constant _ => 0
  | .coord _ => 1
  | .add f g => f.ratLip R + g.ratLip R
  | .mul f g => f.ratLip R * g.ratSize R + f.ratSize R * g.ratLip R

theorem Expr.ratSize_cast {ι : Type*} (R : ℚ) (hR : 0 ≤ (R:ℝ)) (p : Expr ι) :
    (p.ratSize R:ℝ) = (p.size ⟨R,hR⟩:ℝ) := by
  induction p with
  | constant => simp [Expr.ratSize,Expr.size,Rat.cast_abs]
  | coord => rfl
  | add p q hp hq => simp [Expr.ratSize,Expr.size,hp,hq]
  | mul p q hp hq => simp [Expr.ratSize,Expr.size,hp,hq]

theorem Expr.ratLip_cast {ι : Type*} (R : ℚ) (hR : 0 ≤ (R:ℝ)) (p : Expr ι) :
    (p.ratLip R:ℝ) = (p.lip ⟨R,hR⟩:ℝ) := by
  induction p with
  | constant => simp [Expr.ratLip,Expr.lip]
  | coord => simp [Expr.ratLip,Expr.lip]
  | add p q hp hq => simp [Expr.ratLip,Expr.lip,hp,hq]
  | mul p q hp hq => simp [Expr.ratLip,Expr.lip,Expr.ratSize_cast R hR,hp,hq]

def radiusQ (M : ℚ) : ℚ := max 1 M
def explicitLd (K : ℕ) (M : ℚ) : ℚ := ∑ k : Fin K, (driftExpr k).ratLip (radiusQ M)
def explicitLc (K : ℕ) (M : ℚ) : ℚ := (runningExpr K).ratLip (radiusQ M)
def explicitB (K : ℕ) (M : ℚ) : ℚ := ∑ k : Fin K, (driftExpr k).ratSize (radiusQ M)
def explicitC (K : ℕ) (M : ℚ) : ℚ := (runningExpr K).ratSize (radiusQ M)

theorem radiusQ_bounds (M : ℚ) : (0:ℝ) ≤ (radiusQ M:ℝ) ∧
    (1:ℝ) ≤ (radiusQ M:ℝ) ∧ (M:ℝ) ≤ (radiusQ M:ℝ) := by
  have h : (1:ℝ) ≤ (radiusQ M:ℝ) := by exact_mod_cast (le_max_left (1:ℚ) M)
  exact ⟨zero_le_one.trans h,h,by exact_mod_cast (le_max_right (1:ℚ) M)⟩

theorem assignment_bound {K : ℕ} {M : ℚ} {p : State K × Rates K} (hp : p ∈ block K M)
    (i : Variable K) : |assignment p i| ≤ (radiusQ M:ℝ) := by
  obtain ⟨h0,h1,hM⟩ := radiusQ_bounds M
  rcases i with i | i
  · change |p.1 i| ≤ _
    rw [abs_of_nonneg (hp.1.1 i)]
    exact (z_le_one hp.1 i).trans h1
  · change |p.2 i| ≤ _
    rw [abs_of_nonneg (hp.2.1 i)]
    exact (hp.2.2 i).trans hM

theorem assignment_distance {K : ℕ} (p q : State K × Rates K) (i : Variable K) :
    |assignment p i-assignment q i| ≤ dist p q := by
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  rcases i with i | i
  · exact (by simpa [assignment,Real.norm_eq_abs] using norm_le_pi_norm (p.1-q.1) i :
      |assignment p (Sum.inl i)-assignment q (Sum.inl i)| ≤ ‖p.1-q.1‖).trans (le_max_left _ _)
  · exact (by simpa [assignment,Real.norm_eq_abs] using norm_le_pi_norm (p.2-q.2) i :
      |assignment p (Sum.inr i)-assignment q (Sum.inr i)| ≤ ‖p.2-q.2‖).trans (le_max_right _ _)

theorem explicit_control_model (K : ℕ) (M : ℚ) :
    ∃ L Lc B C : ℝ≥0,
      (L:ℝ) = (explicitLd K M:ℝ) ∧ (Lc:ℝ) = (explicitLc K M:ℝ) ∧
      (B:ℝ) = (explicitB K M:ℝ) ∧ (C:ℝ) = (explicitC K M:ℝ) ∧
      LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M) ∧
      LipschitzOnWith Lc (fun p : State K × Rates K => running p.1 p.2) (block K M) ∧
      (∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B) ∧
      (∀ p ∈ block K M, |running p.1 p.2| ≤ C) := by
  have hR := (radiusQ_bounds M).1
  let R : ℝ≥0 := ⟨radiusQ M,hR⟩
  let L : ℝ≥0 := ∑ k : Fin K, (driftExpr k).lip R
  let B : ℝ≥0 := ∑ k : Fin K, (driftExpr k).size R
  refine ⟨L,(runningExpr K).lip R,B,(runningExpr K).size R,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [L,explicitLd,Expr.ratLip_cast _ hR,R]
  · exact (Expr.ratLip_cast (radiusQ M) hR _).symm
  · simp [B,explicitB,Expr.ratSize_cast _ hR,R]
  · exact (Expr.ratSize_cast (radiusQ M) hR _).symm
  · apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    change ‖dynamics p.1 p.2 k-dynamics q.1 q.2 k‖ ≤ _
    rw [Real.norm_eq_abs, ← eval_driftExpr p, ← eval_driftExpr q]
    refine ((driftExpr k).eval_diff_le_lip R (assignment p) (assignment q)
      (assignment_bound hp) (assignment_bound hq) _ dist_nonneg (assignment_distance p q)).trans ?_
    have hk : (driftExpr k).lip R ≤ L := single_le_sum (fun i _ => zero_le ((driftExpr i).lip R))
      (mem_univ k)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) dist_nonneg
  · apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Real.dist_eq,← eval_runningExpr p,← eval_runningExpr q]
    exact (runningExpr K).eval_diff_le_lip R (assignment p) (assignment q)
      (assignment_bound hp) (assignment_bound hq) _ dist_nonneg (assignment_distance p q)
  · intro p hp
    rw [pi_norm_le_iff_of_nonneg B.coe_nonneg]
    intro k
    rw [Real.norm_eq_abs,← eval_driftExpr p]
    refine ((driftExpr k).eval_le_size R (assignment p) (assignment_bound hp)).trans ?_
    have hk : (driftExpr k).size R ≤ B := single_le_sum (fun i _ => zero_le ((driftExpr i).size R))
      (mem_univ k)
    exact_mod_cast hk
  · intro p hp
    rw [← eval_runningExpr p]
    exact (runningExpr K).eval_le_size R (assignment p) (assignment_bound hp)

#print axioms explicit_control_model
end OnlineTreeControl
