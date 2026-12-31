import SemidiskConvexGraphSlope
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

def graphSpeed (m:ℝ):ℝ:=‖planeCart 1 m‖

theorem graphSpeed_pos (m:ℝ) : 0<graphSpeed m := by
  unfold graphSpeed
  apply norm_pos_iff.mpr
  intro h
  have H:=congrArg euclideanX h
  change (1:ℝ)=0 at H; norm_num at H

theorem graphSpeed_lip (m n:ℝ) : |graphSpeed m-graphSpeed n|≤|m-n| := by
  unfold graphSpeed
  have H:=abs_norm_sub_norm_le (planeCart 1 m) (planeCart 1 n)
  have he:‖planeCart 1 m-planeCart 1 n‖=|m-n|:=by
    rw [←dist_eq_norm]
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [planeCart_dist_sq,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,sq_abs]
  exact H.trans_eq he

theorem euclideanGraph_dist_secant (f:ℝ→ℝ) {x y:ℝ} (hxy:x<y) :
    dist (euclideanGraph f x) (euclideanGraph f y)=(y-x)*graphSpeed (collarSecant f x y) := by
  have hp:0<y-x:=sub_pos.mpr hxy
  have hE:euclideanGraph f y-euclideanGraph f x=(y-x)•planeCart 1 (collarSecant f x y) := by
    ext i
    fin_cases i
    · simp [euclideanGraph,planeCart,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    · simp [euclideanGraph,planeCart,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,collarSecant]
      field_simp [hp.ne']
  rw [dist_comm,dist_eq_norm,hE,norm_smul,Real.norm_eq_abs,abs_of_pos hp,graphSpeed]

theorem graph_metric_asymptotic {f:ℝ→ℝ} (hf:ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    {t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hd:HasDerivAt f m t) {η:ℝ} (hη:0<η) :
    ∃ δ>0,Icc (t-δ) (t+δ)⊆Ioo (0:ℝ) 1 ∧
      ∀ x∈Icc (t-δ) (t+δ),∀ y∈Icc (t-δ) (t+δ),
      (graphSpeed m-η)*dist x y≤dist (euclideanGraph f x) (euclideanGraph f y) ∧
      dist (euclideanGraph f x) (euclideanGraph f y)≤(graphSpeed m+η)*dist x y := by
  obtain ⟨δ,hδ,hsub,H⟩:=concave_deriv_uniform_secants hf ht hd hη
  refine ⟨δ,hδ,hsub,?_⟩
  have H1(x y:ℝ) (hx:x∈Icc (t-δ) (t+δ)) (hy:y∈Icc (t-δ) (t+δ)) (hxy:x<y) :
      (graphSpeed m-η)*dist x y≤dist (euclideanGraph f x) (euclideanGraph f y) ∧
      dist (euclideanGraph f x) (euclideanGraph f y)≤(graphSpeed m+η)*dist x y := by
    have hS:= (graphSpeed_lip (collarSecant f x y) m).trans (H x hx y hy hxy)
    have hB:=abs_le.mp hS
    rw [euclideanGraph_dist_secant f hxy,Real.dist_eq,abs_of_neg (sub_neg.mpr hxy),neg_sub]
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hB.1]) (sub_nonneg.mpr hxy.le)
    · rw [mul_comm (graphSpeed m+η)]
      exact mul_le_mul_of_nonneg_left (by linarith [hB.2]) (sub_nonneg.mpr hxy.le)
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact H1 x y hx hy h
  · subst y; simp
  · rw [dist_comm x y,dist_comm (euclideanGraph f x) (euclideanGraph f y)]
    exact H1 y x hy hx h

#print axioms graphSpeed_pos
#print axioms graphSpeed_lip
#print axioms graph_metric_asymptotic
end SemidiskPhysical
