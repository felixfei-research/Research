import AABPoissonPGFUnique
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1200000

def poissonCountFinCons (d : ℕ) : ℕ × (Fin d→ℕ) ≃ (Fin (d+1)→ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0,fun i => x i.succ)
  left_inv p := by ext <;> simp
  right_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem power_product_mem_unit {d : ℕ} (t : Fin d→ℝ) (h0 : ∀ i,0≤t i) (h1 : ∀ i,t i≤1)
    (x : Fin d→ℕ) : (∏ i,t i^x i)∈Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => pow_nonneg (h0 i) _),
    Finset.prod_le_one (fun i _ => pow_nonneg (h0 i) _) (fun i _ => pow_le_one₀ (h0 i) (h1 i))⟩

theorem multivariate_real_pgf_all_coefficients_zero (d : ℕ) (a : (Fin d→ℕ)→ℝ)
    (ha : Summable (fun x => ‖a x‖))
    (h : ∀ t : Fin d→ℝ, (∀ i,0<t i) → (∀ i,t i≤1) →
      (∑' x,a x*(∏ i,t i^x i))=0) : ∀ x,a x=0 := by
  induction d with
  | zero =>
    intro x
    have H := h (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
    have E : (∑' y : Fin 0→ℕ,a y*(∏ i : Fin 0,(1:ℝ)^y i)) = a x := by
      rw [tsum_eq_single x]
      · simp
      · intro y hy
        exact False.elim (hy (Subsingleton.elim _ _))
    rwa [E] at H
  | succ d ih =>
    let e := poissonCountFinCons d
    let b (k : ℕ) (y : Fin d→ℕ) := a (e (k,y))
    have hn : Summable (fun p : ℕ × (Fin d→ℕ) => ‖b p.1 p.2‖) := e.summable_iff.mpr ha
    have HN := (summable_prod_of_nonneg (f:=fun p : ℕ × (Fin d→ℕ) => ‖b p.1 p.2‖)
      (fun _ => norm_nonneg _)).mp hn
    have hb (k : ℕ) : Summable (fun y => ‖b k y‖) := HN.1 k
    have hzero (k : ℕ) : ∀ t : Fin d→ℝ, (∀ i,0<t i) → (∀ i,t i≤1) →
        (∑' y,b k y*(∏ i,t i^y i)) = 0 := by
      intro t ht0 ht1
      let c (k : ℕ) := ∑' y,b k y*(∏ i,t i^y i)
      have hs (k : ℕ) : Summable (fun y => ‖b k y*(∏ i,t i^y i)‖) :=
        (hb k).of_norm_bounded (fun y => by
          have hh := power_product_mem_unit t (fun i => (ht0 i).le) ht1 y
          rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,Real.norm_of_nonneg hh.1]
          exact mul_le_of_le_one_right (norm_nonneg _) hh.2)
      have hca : Summable (fun k => ‖c k‖) := HN.2.of_norm_bounded (fun k => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_tsum_le_tsum_norm (hs k)).trans
          ((hs k).tsum_le_tsum (fun y => by
            have hh := power_product_mem_unit t (fun i => (ht0 i).le) ht1 y
            rw [norm_mul,Real.norm_of_nonneg hh.1]
            exact mul_le_of_le_one_right (norm_nonneg _) hh.2) (hb k)))
      have hc (v : ℝ) (hv0 : 0<v) (hv1 : v≤1) : (∑' k,c k*v^k)=0 := by
        let w : Fin (d+1)→ℝ := Fin.cons v t
        have hw0 (i : Fin (d+1)) : 0<w i := Fin.cases (by simpa [w] using hv0)
          (fun j => by simpa [w] using ht0 j) i
        have hw1 (i : Fin (d+1)) : w i≤1 := Fin.cases (by simpa [w] using hv1)
          (fun j => by simpa [w] using ht1 j) i
        have H := h w hw0 hw1
        let F (p : ℕ × (Fin d→ℕ)) := b p.1 p.2*(∏ i,t i^p.2 i)*v^p.1
        have hEq (p : ℕ × (Fin d→ℕ)) : a (e p)*(∏ i,w i^(e p) i) = F p := by
          unfold F b w e poissonCountFinCons
          rw [Fin.prod_univ_succ]
          simp [mul_assoc,mul_left_comm,mul_comm]
        rw [← e.tsum_eq] at H
        simp_rw [hEq] at H
        have hnF : Summable F := hn.of_norm_bounded (fun p => by
          have H := power_product_mem_unit t (fun i => (ht0 i).le) ht1 p.2
          unfold F
          rw [norm_mul,norm_mul,Real.norm_of_nonneg H.1,Real.norm_of_nonneg (pow_nonneg hv0.le _)]
          exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) H.1) (pow_le_one₀ hv0.le hv1)).trans
            (mul_le_of_le_one_right (norm_nonneg _) H.2))
        have hnY (k : ℕ) : Summable (fun y => F (k,y)) := by
          have hh : Summable (fun y : Fin d→ℕ => b k y*(∏ i,t i^y i)) :=
            (hs k).of_norm_bounded (fun _ => le_rfl)
          change Summable (fun y : Fin d→ℕ => (b k y*(∏ i,t i^y i))*v^k)
          exact hh.mul_right (v^k)
        rw [hnF.tsum_prod' hnY] at H
        have hP (k : ℕ) : (∑' y,F (k,y)) = c k*v^k := by
          change (∑' y : Fin d→ℕ,(b k y*(∏ i,t i^y i))*v^k) =
            (∑' y : Fin d→ℕ,b k y*(∏ i,t i^y i))*v^k
          rw [tsum_mul_right]
        simp_rw [hP] at H
        exact H
      exact real_pgf_all_coefficients_zero c hca hc k
    intro x
    obtain ⟨⟨k,y⟩,rfl⟩ := e.surjective x
    exact ih (b k) (hb k) (hzero k) y

#print axioms multivariate_real_pgf_all_coefficients_zero
end AABFluid
