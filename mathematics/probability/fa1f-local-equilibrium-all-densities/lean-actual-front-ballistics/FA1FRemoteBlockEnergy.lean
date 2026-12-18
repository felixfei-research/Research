import FA1FRemoteBlockChain
open scoped BigOperators
noncomputable section
namespace FA1FFront

def blockProductNorm {n : ℕ} (q : ℝ) : ℝ := ∑ u : FiniteState n, prefixReference q u

lemma blockProductNorm_eq {n : ℕ} (q : ℝ) : (blockProductNorm (n:=n) q)=1 := by
  induction n with
  | zero => simp [blockProductNorm,prefixReference, Finset.univ_unique]
  | succ n ih =>
      unfold blockProductNorm at ih ⊢
      rw [sum_headChart]
      simp only [Fintype.sum_bool]
      have E (s : Bool) (u : FiniteState n) :
          prefixReference q (Fin.cons s u)=proposalWeight q s*prefixReference q u := by
        unfold prefixReference
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [E,← Finset.mul_sum,ih]
      simp [proposalWeight]

def remoteDirichlet {n : ℕ} (q : ℝ) (π : FiniteState n → ℝ) : ℝ := by
  classical
  exact ∑ u : FiniteState n, ∑ v : FiniteState n,
    if blockMove u v then (π u*prefixReference q v - π v*prefixReference q u)^2 else 0

lemma remoteDirichlet_nonneg {n : ℕ} (q : ℝ) (π : FiniteState n → ℝ) :
    0≤remoteDirichlet q π := by
  classical
  unfold remoteDirichlet
  refine Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>?_))
  split <;> positivity

lemma remoteDirichlet_zero_edge {n : ℕ} (q : ℝ) (π : FiniteState n → ℝ)
    (h : remoteDirichlet q π=0) (u v : FiniteState n) (hm : blockMove u v) :
    π u*prefixReference q v = π v*prefixReference q u := by
  classical
  have hp : ∀ i j : FiniteState n, 0≤
    if blockMove i j then (π i*prefixReference q j - π j*prefixReference q i)^2 else 0 := by
    intro i j
    split <;> positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _=>Finset.sum_nonneg (fun j _=>hp i j))).mp h u (Finset.mem_univ _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hp u j)).mp hz v (Finset.mem_univ _)
  simp only [hm,if_true,pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero] at h0
  exact h0

lemma remoteDirichlet_zero_normalized_edge {n : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (π : FiniteState n → ℝ) (h : remoteDirichlet q π=0)
    (u v : FiniteState n) (hm : blockMove u v) :
    π u/prefixReference q u = π v/prefixReference q v := by
  rw [div_eq_div_iff (prefixReference_pos hq hQ u).ne' (prefixReference_pos hq hQ v).ne']
  exact remoteDirichlet_zero_edge q π h u v hm

lemma remoteDirichlet_zero_constant_on_nonempty {n : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (π : FiniteState n → ℝ) (h : remoteDirichlet q π=0)
    (u v : FiniteState n) (hu : ∃ i,u i=true) (hv : ∃ i,v i=true) :
    π u/prefixReference q u = π v/prefixReference q v := by
  have P (w : FiniteState n) (hp : Relation.ReflTransGen blockMove u w) :
      π u/prefixReference q u = π w/prefixReference q w := by
    induction hp with
    | refl => rfl
    | tail _ hab ih =>
      exact ih.trans (remoteDirichlet_zero_normalized_edge hq hQ π h _ _ hab)
  exact P v (remote_block_nonempty_irreducible u v hu hv)

def healthyBlock {n : ℕ} : FiniteState n := fun _=>false

def remoteMixture {n : ℕ} (q w : ℝ) (u : FiniteState n) : ℝ :=
  if u=healthyBlock then w else (1-w)*prefixReference q u/(1-prefixReference q (healthyBlock : FiniteState n))

/-- The only zero-discrepancy probability laws are precisely the manuscript's
healthy atom plus the Bernoulli product law conditioned on a nonempty block,
with the actual healthy mass fixed. -/
theorem remoteDirichlet_zero_actual_mixture {n : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1)
    (π : FiniteState n → ℝ) (hπ : ∑ u,π u=1) (h : remoteDirichlet q π=0) :
    π=remoteMixture q (π healthyBlock) := by
  classical
  funext u
  by_cases hu : u=healthyBlock
  · simp [remoteMixture,hu]
  let C := π u/prefixReference q u
  let A := (Finset.univ : Finset (FiniteState n)).erase healthyBlock
  have hn (v : FiniteState n) (hv : v≠healthyBlock) : ∃ i,v i=true := by
    by_contra! Hv
    apply hv
    funext i
    cases Hi : v i
    · rfl
    · exact False.elim (Hv i Hi)
  have E (v : FiniteState n) (hv : v∈A) : π v=C*prefixReference q v := by
    have H := remoteDirichlet_zero_constant_on_nonempty hq hQ π h v u
      (hn v (Finset.mem_erase.mp hv).1) (hn u hu)
    exact (div_eq_iff (prefixReference_pos hq hQ v).ne').mp H
  have P : (∑ v∈A, prefixReference q v) = 1-prefixReference q (healthyBlock : FiniteState n) := by
    have H := Finset.sum_erase_add (s:=Finset.univ) (prefixReference q)
      (Finset.mem_univ (healthyBlock : FiniteState n))
    have Hnorm : (∑ w : FiniteState n, prefixReference q w) = 1 := blockProductNorm_eq q
    rw [Hnorm] at H
    exact eq_sub_of_add_eq H
  have PA : 0 < 1-prefixReference q (healthyBlock : FiniteState n) := by
    rw [← P]
    exact Finset.sum_pos (fun v _=>prefixReference_pos hq hQ v)
      ⟨u,Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩⟩
  have Q : (∑ v∈A,π v)=1-π healthyBlock := by
    have H := Finset.sum_erase_add (s:=Finset.univ) π (Finset.mem_univ (healthyBlock : FiniteState n))
    rw [hπ] at H
    exact eq_sub_of_add_eq H
  have HC : C*(1-prefixReference q (healthyBlock : FiniteState n))=1-π healthyBlock := by
    rw [← P,Finset.mul_sum,← Q]
    exact (Finset.sum_congr rfl E).symm
  have HC' := (eq_div_iff PA.ne').mpr HC
  unfold remoteMixture
  rw [if_neg hu,E u (Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩),HC']
  ring

#print axioms remoteDirichlet_zero_actual_mixture
end FA1FFront
