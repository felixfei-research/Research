import ActualWalkerDrift
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
open scoped BigOperators
namespace XuSchwarz

abbrev AscPair (N : ℕ) := Fin N × Fin N

def ascPairs (N : ℕ) : Finset (AscPair N) :=
  Finset.univ.filter fun p => p.1<p.2

def lexBefore {N : ℕ} (p q : AscPair N) : Prop :=
  p.1<q.1 ∨ p.1=q.1 ∧ p.2<q.2

instance {N : ℕ} (p q : AscPair N) : Decidable (lexBefore p q) := by
  unfold lexBefore; infer_instance

def pairedPairs (N : ℕ) : Finset (AscPair N × AscPair N) :=
  (ascPairs N ×ˢ ascPairs N).filter fun P => lexBefore P.1 P.2

def incidence {N : ℕ} (p : AscPair N) (r : Fin N) : ℝ :=
  (if r=p.2 then 1 else 0)-(if r=p.1 then 1 else 0)

theorem pair_incidence_dot {N : ℕ} (p q : AscPair N) :
    ∑ r : Fin N,incidence p r*incidence q r =
      (if p.2=q.2 then (1:ℝ) else 0)+(if p.1=q.1 then 1 else 0)-
        (if p.1=q.2 then 1 else 0)-(if p.2=q.1 then 1 else 0) := by
  simp only [incidence,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem pairs_overlap_lex {N : ℕ} {P : AscPair N × AscPair N} (hP : P∈pairedPairs N) :
    ¬P.1.1=P.2.2 := by
  simp only [pairedPairs,ascPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,lexBefore] at hP
  rcases hP with ⟨⟨h₁,h₂⟩,h₃|⟨h₃,_⟩⟩
  · exact ne_of_lt (h₃.trans h₂)
  · rw [h₃]; exact ne_of_lt h₂

theorem paired_same_source {N : ℕ} (w : AscPair N→ℝ) :
    (∑ P ∈ (pairedPairs N).filter (fun P=>P.1.1=P.2.1),w P.1*w P.2)=
     ∑ t∈ascendingTriples N,w (t.1,t.2.1)*w (t.1,t.2.2) := by
  refine Finset.sum_bij (fun P _ => (P.1.1,P.1.2,P.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    simp only [pairedPairs,ascPairs,ascendingTriples,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and,lexBefore] at h ⊢
    rcases h with ⟨⟨⟨h₁,h₂⟩,hh⟩,he⟩
    subst k
    simp [h₁] at hh ⊢
    exact hh
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h ⟨⟨i',j'⟩,⟨k',l'⟩⟩ h' he
    have hk := (Finset.mem_filter.mp h).2
    have hk' := (Finset.mem_filter.mp h').2
    change i=k at hk
    change i'=k' at hk'
    subst k; subst k'
    have hxyz : i=i' ∧ j=j' ∧ l=l' := by simpa only [Prod.mk.injEq] using he
    rcases hxyz with ⟨rfl,rfl,rfl⟩
    rfl
  · rintro ⟨i,j,k⟩ ht
    have ⟨h₁,h₂⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨((i,j),(i,k)),?_,rfl⟩
    simp [pairedPairs,ascPairs,lexBefore,h₁,h₂,h₁.trans h₂]
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    have hk := (Finset.mem_filter.mp h).2
    change i=k at hk
    subst k
    rfl

theorem paired_same_target {N : ℕ} (w : AscPair N→ℝ) :
    (∑ P ∈ (pairedPairs N).filter (fun P=>P.1.2=P.2.2),w P.1*w P.2)=
     ∑ t∈ascendingTriples N,w (t.1,t.2.2)*w (t.2.1,t.2.2) := by
  refine Finset.sum_bij (fun P _ => (P.1.1,P.2.1,P.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    simp only [pairedPairs,ascPairs,ascendingTriples,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and,lexBefore] at h ⊢
    rcases h with ⟨⟨⟨h₁,h₂⟩,hh⟩,he⟩
    subst l
    simpa [h₂] using hh
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h ⟨⟨i',j'⟩,⟨k',l'⟩⟩ h' he
    have hk := (Finset.mem_filter.mp h).2
    have hk' := (Finset.mem_filter.mp h').2
    change j=l at hk
    change j'=l' at hk'
    subst l; subst l'
    have hi := congrArg Prod.fst he
    have hkk := congrArg (fun t=>(t : Fin N×Fin N×Fin N).2.1) he
    have hj := congrArg (fun t=>(t : Fin N×Fin N×Fin N).2.2) he
    simp_all
  · rintro ⟨i,j,k⟩ ht
    have ⟨h₁,h₂⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨((i,k),(j,k)),by simp [pairedPairs,ascPairs,lexBefore,h₁,h₂,h₁.trans h₂], rfl⟩
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    have hk := (Finset.mem_filter.mp h).2
    change j=l at hk
    subst l
    rfl

theorem paired_head_tail {N : ℕ} (w : AscPair N→ℝ) :
    (∑ P ∈ (pairedPairs N).filter (fun P=>P.1.2=P.2.1),w P.1*w P.2)=
     ∑ t∈ascendingTriples N,w (t.1,t.2.1)*w (t.2.1,t.2.2) := by
  refine Finset.sum_bij (fun P _ => (P.1.1,P.1.2,P.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    simp only [pairedPairs,ascPairs,ascendingTriples,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and,lexBefore] at h ⊢
    rcases h with ⟨⟨⟨h₁,h₂⟩,hh⟩,he⟩
    subst k
    exact ⟨h₁,h₂⟩
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h ⟨⟨i',j'⟩,⟨k',l'⟩⟩ h' he
    have hk := (Finset.mem_filter.mp h).2
    have hk' := (Finset.mem_filter.mp h').2
    change j=k at hk
    change j'=k' at hk'
    subst k; subst k'
    have hi := congrArg Prod.fst he
    have hj := congrArg (fun t=>(t : Fin N×Fin N×Fin N).2.1) he
    have hl := congrArg (fun t=>(t : Fin N×Fin N×Fin N).2.2) he
    simp_all
  · rintro ⟨i,j,k⟩ ht
    have ⟨h₁,h₂⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨((i,j),(j,k)),by simp [pairedPairs,ascPairs,lexBefore,h₁,h₂], rfl⟩
  · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    have hk := (Finset.mem_filter.mp h).2
    change j=k at hk
    subst k
    rfl

noncomputable def crossGenerator {N : ℕ} (w : AscPair N→ℝ) : ℝ :=
  ∑ P∈pairedPairs N,(∑ r : Fin N,incidence P.1 r*incidence P.2 r)*w P.1*w P.2

theorem cross_generator_is_signed {N : ℕ} (x v : Fin N→ℝ) (g : ℝ→ℝ→ℝ) :
    crossGenerator (fun p=>g (x p.2-x p.1) (v p.2-v p.1))=signedTripleSum N x v g := by
  let w : AscPair N→ℝ := fun p=>g (x p.2-x p.1) (v p.2-v p.1)
  unfold crossGenerator
  change (∑ P∈pairedPairs N,(∑ r : Fin N,incidence P.1 r*incidence P.2 r)*w P.1*w P.2)=_
  have H : (∑ P∈pairedPairs N,(∑ r : Fin N,incidence P.1 r*incidence P.2 r)*w P.1*w P.2)=
      (∑ P∈pairedPairs N,(if P.1.2=P.2.2 then w P.1*w P.2 else 0))+
        (∑ P∈pairedPairs N,(if P.1.1=P.2.1 then w P.1*w P.2 else 0))-
        (∑ P∈pairedPairs N,(if P.1.2=P.2.1 then w P.1*w P.2 else 0)) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    rw [pair_incidence_dot,if_neg (pairs_overlap_lex hP)]
    split_ifs <;> ring
  rw [H,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    paired_same_target,paired_same_source,paired_head_tail]
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  unfold signedTripleSum
  apply Finset.sum_congr rfl
  intro t ht
  dsimp [w]
  ring

end XuSchwarz
