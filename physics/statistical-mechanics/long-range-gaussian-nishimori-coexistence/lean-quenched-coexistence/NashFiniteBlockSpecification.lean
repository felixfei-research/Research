import NashKernelContinuity
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def spinPartition {V : Type*} [DecidableEq V] (A : Finset V) : Spin V ≃ Spin A × Spin {i : V // i ∉ A} :=
  Equiv.piEquivPiSubtypeProd (fun i=>i∈A) (fun _=>Bool)

lemma spinPartition_left {V : Type*} [DecidableEq V] (A : Finset V) (s : Spin V) (i : A) :
    (spinPartition A s).1 i = s i := rfl
lemma spinPartition_right {V : Type*} [DecidableEq V] (A : Finset V) (s : Spin V) (i : {i : V // i∉A}) :
    (spinPartition A s).2 i = s i := rfl

def finiteBlockLogit {n : ℕ} (A : Finset (Fin n)) (β : ℝ) (J : LocalEdge n→ℝ)
    (o : Spin {i : Fin n // i∉A}) (v : Spin A) : ℝ :=
  energy edgeLeft edgeRight (fun _=>β) J ((spinPartition A).symm (v,o))

/-- Exact finite-box conditional identity under the actual normalized Gibbs weights. -/
theorem finite_exterior_gibbs_conditional {n : ℕ} (A : Finset (Fin n)) (β : ℝ)
    (J : LocalEdge n→ℝ) (f : Spin A→ℝ) (g : Spin {i : Fin n // i∉A}→ℝ) :
    (∑ s : Spin (Fin n), posteriorWeight edgeLeft edgeRight (fun _=>β) J s *
      (g (spinPartition A s).2 * f (spinPartition A s).1)) =
      ∑ s : Spin (Fin n), posteriorWeight edgeLeft edgeRight (fun _=>β) J s *
       (g (spinPartition A s).2*probGibbsMean (finiteBlockLogit A β J (spinPartition A s).2) f) := by
  let p := spinPartition A
  rw [← p.symm.sum_comp,← p.symm.sum_comp]
  simp only [show p=spinPartition A from rfl, Equiv.apply_symm_apply]
  -- Orient the product sum by exterior assignment.
  let E := Equiv.prodComm (Spin A) (Spin {i : Fin n // i∉A})
  rw [← E.symm.sum_comp,← E.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.prodComm_symm, Equiv.prodComm_apply]
  apply Finset.sum_congr rfl
  intro u _
  let a := finiteBlockLogit A β J u
  let Z := normalizer edgeLeft edgeRight (fun _=>β) J
  have hz : Z≠0 := (normalizer_pos ..).ne'
  have ha : (∑ s,Real.exp (a s))≠0 :=
    (Finset.sum_pos (fun s _=>Real.exp_pos (a s)) Finset.univ_nonempty).ne'
  change (∑ v, Real.exp (a v) / Z * (g u * f v)) =
    ∑ v, Real.exp (a v) / Z * (g u * probGibbsMean a f)
  have EL : (∑ v, Real.exp (a v) / Z * (g u*f v)) =
      (∑ v, Real.exp (a v)*f v)*(g u/Z) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have ER : (∑ v, Real.exp (a v) / Z * (g u*probGibbsMean a f)) =
      (∑ v,Real.exp (a v))*(g u*probGibbsMean a f/Z) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [EL,ER]
  unfold probGibbsMean
  field_simp [ha,hz]

def boxInnerEnergy {n : ℕ} (A : Finset (Fin n)) (J : LocalEdge n→ℝ) (s : Spin A) : ℝ :=
  ∑ e : LocalEdge n, if h : e.val.1∈A ∧ e.val.2∈A then
    J e*sign (s ⟨e.val.1,h.1⟩)*sign (s ⟨e.val.2,h.2⟩) else 0

def boxExteriorEnergy {n : ℕ} (A : Finset (Fin n)) (J : LocalEdge n→ℝ) (s : Spin {i : Fin n // i∉A}) : ℝ :=
  ∑ e : LocalEdge n, if h : e.val.1∉A ∧ e.val.2∉A then
    J e*sign (s ⟨e.val.1,h.1⟩)*sign (s ⟨e.val.2,h.2⟩) else 0

def boxField {n : ℕ} (A : Finset (Fin n)) (J : LocalEdge n→ℝ)
    (s : Spin {i : Fin n // i∉A}) (i : A) : ℝ :=
  ∑ e : LocalEdge n, ((if h : e.val.1=i.val ∧ e.val.2∉A then J e*sign (s ⟨e.val.2,h.2⟩) else 0) +
    (if h : e.val.2=i.val ∧ e.val.1∉A then J e*sign (s ⟨e.val.1,h.2⟩) else 0))

lemma probGibbsMean_add_const {V : Type*} [Fintype V] [Nonempty V]
    (a f : V→ℝ) (c : ℝ) : probGibbsMean (fun s=>a s+c) f=probGibbsMean a f := by
  unfold probGibbsMean
  simp_rw [Real.exp_add,mul_comm _ (Real.exp c),mul_assoc,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

#print axioms finite_exterior_gibbs_conditional

lemma spinPartition_combined {V : Type*} [DecidableEq V] (A : Finset V)
    (v : Spin A) (u : Spin {i : V // i∉A}) (j : V) :
    (spinPartition A).symm (v,u) j = if h : j∈A then v ⟨j,h⟩ else u ⟨j,h⟩ := rfl

theorem actual_box_logit_split {n : ℕ} (A : Finset (Fin n)) (β : ℝ) (J : LocalEdge n→ℝ)
    (u : Spin {i : Fin n // i∉A}) (v : Spin A) :
    finiteBlockLogit A β J u v =
      β*(boxInnerEnergy A J v + ∑ i : A,sign (v i)*boxField A J u i) +
        β*boxExteriorEnergy A J u := by
  unfold finiteBlockLogit energy boxInnerEnergy boxExteriorEnergy boxField
  simp only [edgeLeft,edgeRight]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ (α:=LocalEdge n))]
  simp_rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let l := e.val.1
  let r := e.val.2
  change β*J e*pair ((spinPartition A).symm (v,u)) l r =
    β*((if h : l∈A ∧ r∈A then J e*sign (v ⟨l,h.1⟩)*sign (v ⟨r,h.2⟩) else 0) +
      (∑ i : A,sign (v i)*((if h : l=i.val ∧ r∉A then J e*sign (u ⟨r,h.2⟩) else 0) +
      (if h : r=i.val ∧ l∉A then J e*sign (u ⟨l,h.2⟩) else 0)))) +
    β*(if h : l∉A ∧ r∉A then J e*sign (u ⟨l,h.1⟩)*sign (u ⟨r,h.2⟩) else 0)
  unfold pair
  rw [spinPartition_combined,spinPartition_combined]
  by_cases hl : l∈A <;> by_cases hr : r∈A
  · simp [hl,hr]
    ring
  · simp only [hl,hr,dif_pos,dif_neg,not_false_eq_true,and_true,true_and,and_false,
      not_true_eq_false,add_zero,zero_add,mul_zero]
    have H : (∑ i : A,sign (v i)*(if h : l=↑i then J e*sign (u ⟨r,hr⟩) else 0)) =
        sign (v ⟨l,hl⟩)*(J e*sign (u ⟨r,hr⟩)) := by
      classical
      rw [Finset.sum_eq_single (⟨l,hl⟩ : A)]
      · simp
      · intro i _ hi
        have H : l≠i.val := fun h=>hi (Subtype.ext h.symm)
        simp [H]
      · simp
    rw [H]
    ring
  · simp only [hl,hr,dif_pos,dif_neg,not_false_eq_true,and_true,true_and,and_false,
      not_true_eq_false,add_zero,zero_add,mul_zero]
    have H : (∑ i : A,sign (v i)*(if h : r=↑i then J e*sign (u ⟨l,hl⟩) else 0)) =
        sign (v ⟨r,hr⟩)*(J e*sign (u ⟨l,hl⟩)) := by
      classical
      rw [Finset.sum_eq_single (⟨r,hr⟩ : A)]
      · simp
      · intro i _ hi
        have H : r≠i.val := fun h=>hi (Subtype.ext h.symm)
        simp [H]
      · simp
    rw [H]
    ring
  · have hl' (i : A) : l≠i.val := fun h=>hl (h ▸ i.property)
    have hr' (i : A) : r≠i.val := fun h=>hr (h ▸ i.property)
    simp only [hl,hr,hl',hr',false_and,and_false,dif_neg,dif_pos,not_false_eq_true,
      and_self,mul_zero,add_zero,zero_add,Finset.sum_const_zero]
    ring

lemma finite_conditional_block_formula {n : ℕ} (A : Finset (Fin n)) (β : ℝ)
    (J : LocalEdge n→ℝ) (u : Spin {i : Fin n // i∉A}) (f : Spin A→ℝ) :
    probGibbsMean (finiteBlockLogit A β J u) f =
    blockExpectation β (boxInnerEnergy A J) (boxField A J u) f := by
  have E : finiteBlockLogit A β J u = fun v => β*(boxInnerEnergy A J v+∑ i : A,sign (v i)*boxField A J u i)+
      β*boxExteriorEnergy A J u := funext (actual_box_logit_split A β J u)
  rw [E]
  exact probGibbsMean_add_const _ _ _

#print axioms finite_conditional_block_formula
end NishimoriCoexistence
