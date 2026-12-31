import FA1FSubsetAverageCauchy
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem avgOn_local_minorization {X : Type*} [Fintype X] {k : ℕ}
    (π : X→ℝ) {m : ℝ} (hm : 0≤m) (hπ : ∀ x,m≤π x) (s : Finset (Fin k))
    (f : (Fin k→X)→ℝ) (hf : ∀ x,0≤f x) (x y : Fin k→X)
    (hxy : ∀ i∉s,x i=y i) :
    m^s.card*f y≤avgOn π s f x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have E : x=y := funext fun i=>hxy i (by simp)
    simp [E]
  | insert i s hi ih =>
    let z := Function.update x i (y i)
    have Hz : ∀ j∉s,z j=y j := by
      intro j hj
      by_cases H : j=i
      · subst j;simp [z]
      · simp [z,Function.update_of_ne H,hxy j (by simp [hj,H])]
    have H := ih z Hz
    have h0 : 0≤avgOn π s f z := by
      have K := avgOn_monotone π (fun a=>hm.trans (hπ a)) s (fun _=>0) f hf z
      simpa [avgOn,show (avgOnLin π s) (fun _=>0)=0 from map_zero _] using K
    have P : m*(m^s.card*f y)≤π (y i)*avgOn π s f z :=
      (mul_le_mul_of_nonneg_left H hm).trans (mul_le_mul_of_nonneg_right (hπ (y i)) h0)
    have Q : π (y i)*avgOn π s f z≤coordAvg π i (avgOn π s f) x := by
      unfold coordAvg
      refine Finset.single_le_sum (f:=fun a=>π a*avgOn π s f (Function.update x i a)) ?_ (Finset.mem_univ (y i))
      
      · intro a _
        apply mul_nonneg (hm.trans (hπ a))
        have K := avgOn_monotone π (fun a=>hm.trans (hπ a)) s (fun _=>0) f hf (Function.update x i a)
        simpa [avgOn,show (avgOnLin π s) (fun _=>0)=0 from map_zero _] using K
      
    rw [Finset.card_insert_of_notMem hi,avgOn_insert π _ _ hi,pow_succ]
    exact (show m^s.card*m*f y=m*(m^s.card*f y) by ring).le.trans (P.trans Q)

theorem avgOn_local_upper {X : Type*} [Fintype X] {k : ℕ}
    (π : X→ℝ) {m : ℝ} (hm : 0<m) (hm1 : m≤1) (hπ : ∀ x,m≤π x)
    (ℓ : ℕ) (s : Finset (Fin k)) (hs : s.card≤ℓ)
    (f : (Fin k→X)→ℝ) (hf : ∀ x,0≤f x) (x y : Fin k→X)
    (hxy : ∀ i∉s,x i=y i) :
    f y≤(m^ℓ)⁻¹*avgOn π s f x := by
  have H := avgOn_local_minorization π hm.le hπ s f hf x y hxy
  have E : m^ℓ≤m^s.card := pow_le_pow_of_le_one hm.le hm1 hs
  have K := (mul_le_mul_of_nonneg_right E (hf y)).trans H
  exact (le_inv_mul_iff₀ (pow_pos hm ℓ)).mpr (by simpa [mul_comm] using K)

#print axioms avgOn_local_minorization
#print axioms avgOn_local_upper
end FA1FLine
