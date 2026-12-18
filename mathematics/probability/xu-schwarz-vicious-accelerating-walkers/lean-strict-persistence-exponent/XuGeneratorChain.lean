import XuStoppedPaths
import Mathlib.Tactic
open scoped BigOperators
namespace XuSchwarz

theorem lex_before_other {N : ℕ} (p q : AscPair N) :
    (lexBefore p q ∨ lexBefore q p ∨ p=q) ∧
      (lexBefore p q→¬lexBefore q p) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [lexBefore,Prod.mk.injEq]
  omega

theorem pair_square_expansion {N : ℕ} (f : AscPair N→ℝ) :
    (∑ p∈ascPairs N,f p)^2 =
      (∑ p∈ascPairs N,(f p)^2)+2*(∑ P∈pairedPairs N,f P.1*f P.2) := by
  let U := ascPairs N ×ˢ ascPairs N
  have hAll : (∑ p∈ascPairs N,f p)^2 = ∑ P∈U,f P.1*f P.2 := by
    rw [pow_two,Finset.sum_mul_sum]
    dsimp [U]
    rw [Finset.sum_product]
  have hf (P : AscPair N×AscPair N) :
      f P.1*f P.2 = (if lexBefore P.1 P.2 then f P.1*f P.2 else 0)+
         (if lexBefore P.2 P.1 then f P.1*f P.2 else 0)+
          (if P.1=P.2 then f P.1*f P.2 else 0) := by
    rcases (lex_before_other P.1 P.2).1 with h|h|h
    · have hne : P.1≠P.2 := by intro he; simpa [he,lexBefore] using h
      simp [h,(lex_before_other _ _).2 h,hne]
    · have hne : P.1≠P.2 := by intro he; simpa [he,lexBefore] using h
      simp [h,(lex_before_other _ _).2 h,hne]
    · simp [h,lexBefore]
  have hRev : (∑ P∈U.filter (fun P=>lexBefore P.2 P.1),f P.1*f P.2)=
      ∑ P∈pairedPairs N,f P.1*f P.2 := by
    apply Finset.sum_bij (fun P _=>P.swap)
    · intro p hp
      have ⟨⟨h1,h2⟩,h3⟩ := (show (p.1∈ascPairs N ∧ p.2∈ascPairs N) ∧ lexBefore p.2 p.1 by simpa [U] using hp)
      simpa [pairedPairs] using And.intro (And.intro h2 h1) h3
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro p hp
      have ⟨⟨h1,h2⟩,h3⟩ := (show (p.1∈ascPairs N ∧ p.2∈ascPairs N) ∧ lexBefore p.1 p.2 by simpa [pairedPairs] using hp)
      exact ⟨p.swap,by simpa [U] using And.intro (And.intro h2 h1) h3,Prod.swap_swap p⟩
    · intro p hp; exact mul_comm _ _
  have hDiag : (∑ P∈U.filter (fun P=>P.1=P.2),f P.1*f P.2)=∑ p∈ascPairs N,(f p)^2 := by
    apply Finset.sum_bij (fun P _=>P.1)
    · intro p hp
      exact ((Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    · intro a ha b hb heq
      exact Prod.ext heq (((Finset.mem_filter.mp ha).2.symm.trans heq).trans (Finset.mem_filter.mp hb).2)
    · intro p hp; exact ⟨(p,p),by simp [U,hp],rfl⟩
    · intro p hp; rw [← (Finset.mem_filter.mp hp).2,pow_two]
  rw [hAll]
  rw [Finset.sum_congr rfl (fun P _=>hf P)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
    ←Finset.sum_filter, hRev,hDiag]
  change (∑ P∈pairedPairs N,f P.1*f P.2)+_+_ = _
  ring

theorem incidence_velocity_sum {N : ℕ} (p : AscPair N) (v : Walkers N) :
    (∑ i : Fin N,v i*incidence p i)=v p.2-v p.1 := by
  simp [incidence,mul_sub,mul_ite,Finset.sum_sub_distrib]

theorem incidence_sq_sum {N : ℕ} (p : AscPair N) (hp : p∈ascPairs N) :
    (∑ i : Fin N,incidence p i^2)=2 := by
  simp_rw [pow_two]
  have hlt := (Finset.mem_filter.mp hp).2
  rw [pair_incidence_dot]
  simp [ne_of_lt hlt,ne_of_gt hlt]
  norm_num

noncomputable def logProductGenerator {N : ℕ} (v : Walkers N)
    (aVel velLog secondVelLog : AscPair N→ℝ) : ℝ :=
  (∑ i : Fin N,v i*(∑ p∈ascPairs N,incidence p i*aVel p))+
    (1/2:ℝ)*(∑ i : Fin N,
      ((∑ p∈ascPairs N,incidence p i*velLog p)^2+
      (∑ p∈ascPairs N,incidence p i^2*secondVelLog p)))

theorem actual_product_generator_algebra {N : ℕ} (v : Walkers N)
    (da dv dvv : AscPair N→ℝ)
    (hScalar : ∀ p∈ascPairs N, (v p.2-v p.1)*da p+dvv p+(dv p)^2=0) :
    logProductGenerator v da dv dvv = crossGenerator dv := by
  unfold logProductGenerator
  have ha : (∑ i : Fin N,v i*(∑ p∈ascPairs N,incidence p i*da p))=
      ∑ p∈ascPairs N,(v p.2-v p.1)*da p := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [←mul_assoc,←Finset.sum_mul,incidence_velocity_sum]
  have hb : (∑ i : Fin N, ∑ p∈ascPairs N,(incidence p i*dv p)^2)=
       2*(∑ p∈ascPairs N,(dv p)^2) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [mul_pow,←Finset.sum_mul,incidence_sq_sum p hp]
  have hc : (∑ i : Fin N,∑ p∈ascPairs N,incidence p i^2*dvv p)=
       2*(∑ p∈ascPairs N,dvv p) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [←Finset.sum_mul,incidence_sq_sum p hp]
  have hd : (∑ i : Fin N,∑ P∈pairedPairs N,(incidence P.1 i*dv P.1)*(incidence P.2 i*dv P.2))=
       crossGenerator dv := by
    rw [Finset.sum_comm]
    unfold crossGenerator
    apply Finset.sum_congr rfl
    intro P hP
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have he : (∑ p∈ascPairs N,(v p.2-v p.1)*da p)+(∑ p∈ascPairs N,dvv p)+(∑ p∈ascPairs N,(dv p)^2)=0 := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hScalar
  simp_rw [pair_square_expansion]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ha,hb,hc,hd]
  linarith

end XuSchwarz
