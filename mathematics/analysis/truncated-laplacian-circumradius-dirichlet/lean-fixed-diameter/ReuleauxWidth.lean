import ReuleauxCones
namespace TruncatedCircumradius
open Set Metric
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def ConstantWidth (K : Set V) (D : ℝ) : Prop :=
  ∀ u : V, ‖u‖=1 → WidthWitness K D u

theorem triangle_edges_span (h₂ : Module.finrank ℝ V = 2) {a b c : V} {D : ℝ} (hD : 0<D)
    (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D) :
    ∀ u : V, ∃ α β : ℝ, u=α • (b-a)+β • (c-a) := by
  let p := b-a
  let q := c-a
  have hpp : @inner ℝ V _ p p = D^2 := by rw [real_inner_self_eq_norm_sq,hab]
  have hqq : @inner ℝ V _ q q = D^2 := by rw [real_inner_self_eq_norm_sq,hac]
  have hpq : @inner ℝ V _ p q = D^2/2 := by
    have H := norm_sub_sq_real p q
    change ‖(b-a)-(c-a)‖^2 = ‖b-a‖^2-2*@inner ℝ V _ p q+‖c-a‖^2 at H
    rw [show b-a-(c-a)=b-c by abel,hbc,hab,hac] at H
    linarith
  have hqp : @inner ℝ V _ q p = D^2/2 := (real_inner_comm _ _).trans hpq
  have hi : LinearIndependent ℝ ![p,q] := by
    rw [LinearIndependent.pair_iffₛ]
    intro s t s' t' H
    have H₁ := congrArg (fun v => @inner ℝ V _ v p) H
    have H₂ := congrArg (fun v => @inner ℝ V _ v q) H
    simp only [inner_add_left,real_inner_smul_left,hpp,hpq,hqp,hqq] at H₁ H₂
    have H₁' : (s+t/2)*D^2=(s'+t'/2)*D^2 := by linarith
    have H₂' : (s/2+t)*D^2=(s'/2+t')*D^2 := by linarith
    have H₁'' := mul_right_cancel₀ (pow_ne_zero 2 hD.ne') H₁'
    have H₂'' := mul_right_cancel₀ (pow_ne_zero 2 hD.ne') H₂'
    constructor <;> linarith
  let B := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h₂])
  intro u
  refine ⟨B.repr u 0,B.repr u 1,?_⟩
  have H := B.sum_repr u
  rw [Fin.sum_univ_two] at H
  simpa [B,p,q] using H.symm

theorem reuleaux_has_constantWidth (h₂ : Module.finrank ℝ V = 2) {a b c : V} {D : ℝ}
    (hD : 0<D) (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D) :
    ConstantWidth (threeDisks a b c D) D :=
  reuleaux_width_of_edges_span hD hab hac hbc (triangle_edges_span h₂ hD hab hac hbc)

theorem dist_le_of_constantWidth {K : Set V} {D : ℝ} (hD : 0 ≤ D)
    (hw : ConstantWidth K D) {x y : V} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ D := by
  by_cases h : x=y
  · simpa [h] using hD
  let r := ‖x-y‖
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let u := r⁻¹ • (x-y)
  have hu : ‖u‖=1 := by
    change ‖r⁻¹ • (x-y)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have H := (hw u hu).1 x hx y hy
  change @inner ℝ V _ (r⁻¹ • (x-y)) (x-y) ≤ D at H
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at H
  change r⁻¹*r^2 ≤ D at H
  rw [pow_two,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at H
  simpa [r,dist_eq_norm] using H

theorem constantWidth_diam {K : Set V} {D : ℝ} (hD : 0<D)
    (hw : ConstantWidth K D) (hn : Nontrivial V) : Metric.diam K = D := by
  letI := hn
  have hb : Bornology.IsBounded K :=
    Metric.isBounded_iff.2 ⟨D,fun x hx y hy => dist_le_of_constantWidth hD.le hw hx hy⟩
  apply le_antisymm (Metric.diam_le_of_forall_dist_le hD.le (fun x hx y hy =>
    dist_le_of_constantWidth hD.le hw hx hy))
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : (sphere (0:V) 1).Nonempty)
  have hu' : ‖u‖=1 := by simpa [mem_sphere,dist_zero_right] using hu
  obtain ⟨x,hx,y,hy,he⟩ := (hw u hu').2
  have H := real_inner_le_norm u (x-y)
  rw [he,hu',one_mul,← dist_eq_norm] at H
  exact H.trans (dist_le_diam_of_mem hb hx hy)
end
end TruncatedCircumradius
