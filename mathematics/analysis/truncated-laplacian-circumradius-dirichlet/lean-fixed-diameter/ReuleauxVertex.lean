import DiameterCorollary
namespace TruncatedCircumradius
open Set Metric
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def threeDisks (a b c : V) (D : ℝ) : Set V :=
  closedBall a D ∩ (closedBall b D ∩ closedBall c D)

def WidthWitness (K : Set V) (D : ℝ) (u : V) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, @inner ℝ V _ u (x-y) ≤ D) ∧
    ∃ x ∈ K, ∃ y ∈ K, @inner ℝ V _ u (x-y) = D

theorem widthWitness_neg {K : Set V} {D : ℝ} {u : V} (h : WidthWitness K D (-u)) :
    WidthWitness K D u := by
  constructor
  · intro x hx y hy
    have H := h.1 y hy x hx
    rwa [inner_neg_left,← inner_neg_right,neg_sub] at H
  · obtain ⟨x,hx,y,hy,H⟩ := h.2
    refine ⟨y,hy,x,hx,?_⟩
    rwa [inner_neg_left,← inner_neg_right,neg_sub] at H

theorem width_at_triangle_vertex {a b c u : V} {D α β : ℝ} (hD : 0 < D)
    (hab : ‖b-a‖ = D) (hac : ‖c-a‖ = D) (hbc : ‖b-c‖ = D)
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hc : u = α • (D⁻¹ • (b-a)) + β • (D⁻¹ • (c-a))) :
    WidthWitness (threeDisks a b c D) D u := by
  let p := D⁻¹ • (b-a)
  let q := D⁻¹ • (c-a)
  have hpu : ‖p‖ = 1 := by simp [p,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hab,hD.ne']
  have hqu : ‖q‖ = 1 := by simp [q,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hac,hD.ne']
  have hpq_d : ‖p-q‖ = 1 := by
    rw [show p-q = D⁻¹ • (b-c) by dsimp [p,q]; rw [← smul_sub]; congr 1; abel]
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hD,hbc,hD.ne']
  have hpq : @inner ℝ V _ p q = 1/2 := by
    have H := norm_sub_sq_real p q
    rw [hpq_d,hpu,hqu] at H
    linarith
  have hqp : @inner ℝ V _ q p = 1/2 := (real_inner_comm _ _).trans hpq
  change u = α • p + β • q at hc
  have hsum : 1 ≤ α+β := by
    have H := norm_add_le (α • p) (β • q)
    have Hα : ‖α • p‖ = α := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα,hpu,mul_one]
    have Hβ : ‖β • q‖ = β := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ,hqu,mul_one]
    rw [← hc,hu,Hα,Hβ] at H
    exact H
  have hup : 1/2 ≤ @inner ℝ V _ u p := by
    rw [hc,inner_add_left,real_inner_smul_left p p α,real_inner_smul_left q p β]
    change 1/2 ≤ α * @inner ℝ V _ p p + β * @inner ℝ V _ q p
    rw [real_inner_self_eq_norm_sq,hpu,hqp]
    linarith
  have huq : 1/2 ≤ @inner ℝ V _ u q := by
    rw [hc,inner_add_left,real_inner_smul_left p q α,real_inner_smul_left q q β]
    change 1/2 ≤ α * @inner ℝ V _ p q + β * @inner ℝ V _ q q
    rw [real_inner_self_eq_norm_sq,hqu,hpq]
    linarith
  have hpb : b-a = D • p := by dsimp [p]; rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul]
  have hqc : c-a = D • q := by dsimp [q]; rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul]
  have hdisks (z : V) (hz : z ∈ threeDisks a b c D) :
      0 ≤ @inner ℝ V _ u (z-a) ∧ @inner ℝ V _ u (z-a) ≤ D := by
    have hza : ‖z-a‖ ≤ D := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz.1
    have hzb : ‖z-b‖ ≤ D := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz.2.1
    have hzc : ‖z-c‖ ≤ D := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz.2.2
    have hpositive (m : V) (v : V) (hm : ‖m-a‖=D) (hzm : ‖z-m‖≤D)
        (hrep : m-a=D • v) : 0 ≤ @inner ℝ V _ v (z-a) := by
      have H := norm_sub_sq_real (z-a) (m-a)
      rw [show z-a-(m-a)=z-m by abel,hm,hrep,real_inner_smul_right,
        real_inner_comm v (z-a)] at H
      by_contra! hn
      nlinarith [norm_nonneg (z-m),sq_nonneg ‖z-a‖,mul_neg_of_pos_of_neg hD hn]
    have hp' := hpositive b p hab hzb hpb
    have hq' := hpositive c q hac hzc hqc
    constructor
    · rw [hc,inner_add_left,real_inner_smul_left p (z-a) α,real_inner_smul_left q (z-a) β]
      exact add_nonneg (mul_nonneg hα hp') (mul_nonneg hβ hq')
    · exact ((real_inner_le_norm u (z-a)).trans (by simpa [hu] using hza))
  have Ha : a ∈ threeDisks a b c D := by
    refine ⟨mem_closedBall_self hD.le,?_,?_⟩
    · rw [mem_closedBall,dist_comm,dist_eq_norm,hab]
    · rw [mem_closedBall,dist_comm,dist_eq_norm,hac]
  have Hx : a+D • u ∈ threeDisks a b c D := by
    constructor
    · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hu,mul_one]
    · have hbound (m v : V) (hm : ‖v‖=1) (hmv : m-a = D • v)
          (hUv : 1/2 ≤ @inner ℝ V _ u v) : a+D • u ∈ closedBall m D := by
        rw [mem_closedBall,dist_eq_norm,show a+D • u-m=D • u-(m-a) by abel,
          hmv,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
        have H := norm_sub_sq_real u v
        rw [hu,hm] at H
        have H' : ‖u-v‖ ≤ 1 := by nlinarith [norm_nonneg (u-v)]
        simpa using mul_le_mul_of_nonneg_left H' hD.le
      exact ⟨hbound b p hpu hpb hup,hbound c q hqu hqc huq⟩
  refine ⟨?_,a+D • u,Hx,a,Ha,?_⟩
  · intro x hx y hy
    have h1 := (hdisks x hx).2
    have h2 := (hdisks y hy).1
    rw [show x-y=(x-a)-(y-a) by abel,inner_sub_right]
    linarith
  · rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
end
end TruncatedCircumradius
