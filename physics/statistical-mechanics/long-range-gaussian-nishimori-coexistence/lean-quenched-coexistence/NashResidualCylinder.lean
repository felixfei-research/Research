import NashBulkConditional
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def extendJoint (S : Finset LineEdge) (B : Finset ℤ) (x : (S→ℝ)×(B→Bool)) : Joint :=
  (fun e=>if h : e∈S then x.1 ⟨e,h⟩ else 0,fun i=>if h : i∈B then x.2 ⟨i,h⟩ else false)

lemma extendJoint_continuous (S : Finset LineEdge) (B : Finset ℤ) :
    Continuous (extendJoint S B) := by
  unfold extendJoint
  apply Continuous.prodMk
  · apply continuous_pi; intro e
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  · apply continuous_pi; intro i
    split
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const

def continuousResidual (A B : Finset ℤ) (S : Finset LineEdge) (β : ℝ)
    (g : RealBlockTest S B) (f : Spin A→ℝ) (r : ℕ) (p : Joint) : ℝ :=
  jointTest S B g p * (observedBlock A f p - cutoffBlockExpected A β f r p)

lemma continuousResidual_continuous (A B : Finset ℤ) (S : Finset LineEdge) (β : ℝ)
    (g : RealBlockTest S B) (f : Spin A→ℝ) (r : ℕ) :
    Continuous (continuousResidual A B S β g f r) := by
  have HG : Continuous (jointTest S B g) := g.continuous.comp
    ((continuous_pi (fun e=>(continuous_apply e.val).comp continuous_fst)).prodMk
      (continuous_pi (fun i=>(continuous_apply i.val).comp continuous_snd)))
  have HF : Continuous (observedBlock A f) := (continuous_of_discreteTopology : Continuous f).comp
    (continuous_pi (fun i=>(continuous_apply i.val).comp continuous_snd))
  exact HG.mul (HF.sub (cutoffBlockExpected_continuous A β f r))

lemma continuousResidual_bound (A B : Finset ℤ) (S : Finset LineEdge) (β : ℝ)
    (g : RealBlockTest S B) (f : Spin A→ℝ) (r : ℕ) {C : ℝ} (hf : ∀ s, |f s|≤C) (p : Joint) :
    |continuousResidual A B S β g f r p| ≤ 2*‖g‖*C := by
  unfold continuousResidual observedBlock
  rw [abs_mul]
  have V := (abs_sub _ _).trans (add_le_add (hf (A.restrict p.2))
    (blockExpected_abs β (infiniteInsideEnergy A p.1) (fun i=>boundaryFieldCutoff A i.val p r) hf))
  have H := mul_le_mul (jointTest_bound g p) V (abs_nonneg _) (norm_nonneg g)
  exact H.trans_eq (by ring)

lemma continuousResidual_finite_support (A B : Finset ℤ) (S : Finset LineEdge) (β : ℝ)
    (g : RealBlockTest S B) (f : Spin A→ℝ) (r : ℕ) :
    ∃ (U : Finset LineEdge) (V : Finset ℤ), ∀ p q : Joint,
      (∀ e∈U, p.1 e=q.1 e) → (∀ i∈V,p.2 i=q.2 i) →
      continuousResidual A B S β g f r p=continuousResidual A B S β g f r q := by
  obtain ⟨U,V,H⟩ := cutoffBlockExpected_finite_support A β f r
  refine ⟨U∪S,(V∪A)∪B,?_⟩
  intro p q he hi
  unfold continuousResidual
  rw [H p q (fun e h=>he e (Finset.mem_union_left _ h))
    (fun i h=>hi i (Finset.mem_union_left _ (Finset.mem_union_left _ h)))]
  have E₁ : jointTest S B g p=jointTest S B g q := by
    unfold jointTest
    congr 1
    exact Prod.ext
      (funext fun e=>he e.val (Finset.mem_union_right _ e.property))
      (funext fun i=>hi i.val (Finset.mem_union_right _ i.property))
  have E₂ : observedBlock A f p=observedBlock A f q := by
    unfold observedBlock
    congr 1
    exact funext fun i=>hi i.val (Finset.mem_union_left _ (Finset.mem_union_right _ i.property))
  rw [E₁,E₂]

lemma continuousResidual_as_real_cylinder (A B : Finset ℤ) (S : Finset LineEdge) (β : ℝ)
    (g : RealBlockTest S B) (f : Spin A→ℝ) (r : ℕ) {C : ℝ} (hf : ∀ s, |f s|≤C) :
    ∃ (U : Finset LineEdge) (V : Finset ℤ) (q : RealBlockTest U V), ∀ p : Joint,
      continuousResidual A B S β g f r p = q ((fun e : U=>p.1 e.val), V.restrict p.2) := by
  obtain ⟨U,V,H⟩ := continuousResidual_finite_support A B S β g f r
  let ψ := continuousResidual A B S β g f r ∘ extendJoint U V
  have hb (x : (U→ℝ)×(V→Bool)) : |ψ x|≤2*‖g‖*C :=
    continuousResidual_bound A B S β g f r hf _
  refine ⟨U,V,⟨⟨ψ,(continuousResidual_continuous A B S β g f r).comp (extendJoint_continuous U V)⟩,
    ⟨2*(2*‖g‖*C),fun x y=>?_⟩⟩,?_⟩
  · rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by ring))
  · intro p
    change _ = continuousResidual A B S β g f r
      (extendJoint U V ((fun e : U=>p.1 e.val), V.restrict p.2))
    exact H p _ (fun e he=>by simp [extendJoint,he]) (fun i hi=>by simp [extendJoint,hi])

end NishimoriCoexistence
