import QuasimodeResidual
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CriticalChargeGevrey
variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mappedQuasimode (J : D →ₗ[ℝ] H) (u : ℕ→D) (z:ℝ) (n:ℕ) :
    J (Quasimode.U u z n) = Quasimode.U (J∘u) z n := by
  simp [Quasimode.U,Function.comp_def]

theorem true_domain_residual (J A W : D→ₗ[ℝ] H) (u : ℕ→D) (e : ℕ→ℝ) (z:ℝ) (n:ℕ)
    (hA : A (u 0)=0)
    (hrec : ∀ j<n,A (u (j+1))+W (u j)=∑ k∈range (j+1),e (k+1) • J (u (j-k))) :
    A (Quasimode.U u z n)+z • W (Quasimode.U u z n)-Quasimode.Λ e z n • J (Quasimode.U u z n)=
      z^(n+1) • W (u n)- ∑ p ∈ (Quasimode.pairs n).filter (fun p => n<p.1+1+p.2),
        Quasimode.term (J∘u) e z p := by
  have hlow :
      A (Quasimode.U u z n)+z • W (Quasimode.U u z n) =
       (∑ p∈(Quasimode.pairs n).filter (fun p=>p.1+p.2<n),Quasimode.term (J∘u) e z p)+z^(n+1)•W (u n) := by
    unfold Quasimode.U
    simp only [map_sum,map_smul]
    rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j=>z^j • W (u j))]
    simp only [pow_zero,one_smul,hA,add_zero,smul_add,Finset.smul_sum,smul_smul]
    rw [show z*z^n=z^(n+1) by rw [pow_succ,mul_comm],←add_assoc,←Finset.sum_add_distrib]
    rw [←Quasimode.convolution_low (J∘u) e z n]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show z*z^j=z^(j+1) by rw [pow_succ,mul_comm],←smul_add,hrec j (Finset.mem_range.mp hj)]
    rfl
  rw [hlow,mappedQuasimode,Quasimode.convolution_full]
  have hpart := Finset.sum_filter_add_sum_filter_not (Quasimode.pairs n)
    (fun p=>p.1+p.2<n) (Quasimode.term (J∘u) e z)
  have hf : (Quasimode.pairs n).filter (fun p=>¬p.1+p.2<n) =
      (Quasimode.pairs n).filter (fun p=>n<p.1+1+p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm,hn⟩; exact ⟨hm,by omega⟩
    · rintro ⟨hm,hn⟩; exact ⟨hm,by omega⟩
  rw [hf] at hpart
  rw [←hpart]
  abel

theorem pair_count_absorbed (n : ℕ) : n*(n+1)+1 ≤ 4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    exact (show (n+1)*(n+1+1)+1≤(n*(n+1)+1)*4 by nlinarith).trans (Nat.mul_le_mul_right 4 ih)

theorem actual_residual_geometric_bound (J A W : D→ₗ[ℝ] H)
    (u : ℕ→D) (e : ℕ→ℝ) {z G B : ℝ} (hz : 0≤z) (hG : 0≤G) (hB : 0≤B)
    (hsmall : z*G≤1) (n : ℕ)
    (hA : A (u 0)=0)
    (hrec : ∀ j<n,A (u (j+1))+W (u j)=∑ k∈range (j+1),e (k+1) • J (u (j-k)))
    (hW : ‖W (u n)‖≤B*G^n)
    (hpair : ∀ i<n,∀ j≤n,|e (i+1)| * ‖J (u j)‖ ≤ B*G^(i+j)) :
    ‖A (Quasimode.U u z n)+z • W (Quasimode.U u z n)-
       Quasimode.Λ e z n • J (Quasimode.U u z n)‖ ≤ B*z*(4*z*G)^n := by
  let s := (Quasimode.pairs n).filter (fun p=>n<p.1+1+p.2)
  have hzG : 0≤z*G := mul_nonneg hz hG
  have hTerm (p : ℕ×ℕ) (hp : p∈s) : ‖Quasimode.term (J∘u) e z p‖≤ B*z*(z*G)^n := by
    have H : (p.1<n ∧ p.2<n+1) ∧ n<p.1+1+p.2 := by
      simpa [s,Quasimode.pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] using hp
    unfold Quasimode.term
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz,Function.comp_apply]
    have Hpow : (z*G)^(p.1+p.2)≤(z*G)^n := pow_le_pow_of_le_one hzG hsmall (by omega)
    calc
      _ = z^(p.1+1+p.2)*(|e (p.1+1)| *‖J (u p.2)‖) := by ring
      _ ≤ z^(p.1+1+p.2)*(B*G^(p.1+p.2)) :=
        mul_le_mul_of_nonneg_left (hpair _ H.1.1 _ (by omega)) (by positivity)
      _ = B*z*(z*G)^(p.1+p.2) := by rw [mul_pow,show p.1+1+p.2=p.1+p.2+1 by omega,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Hpow (by positivity)
  have hCard : s.card≤n*(n+1) := by
    exact (Finset.card_filter_le _ _).trans (by simp [Quasimode.pairs])
  have hSum : ‖∑ p∈s,Quasimode.term (J∘u) e z p‖ ≤ (n*(n+1):ℝ)*(B*z*(z*G)^n) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
  have hLast : ‖z^(n+1) • W (u n)‖≤B*z*(z*G)^n := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by rw [pow_succ,mul_pow]; ring)
  rw [true_domain_residual J A W u e z n hA hrec]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (n*(n+1)+1:ℝ)*(B*z*(z*G)^n) := by dsimp [s] at hSum; linarith
    _ ≤ 4^n*(B*z*(z*G)^n) := mul_le_mul_of_nonneg_right (by exact_mod_cast pair_count_absorbed n) (by positivity)
    _ = B*z*(4*z*G)^n := by rw [show 4*z*G=4*(z*G) by ring,mul_pow]; ring

theorem positive_power_sum_le (q : ℝ) (hq : 0≤q) (hhalf : q≤1/2) (n:ℕ) :
    (∑ j∈range n,q^(j+1)) ≤ 2*q := by
  induction n with
  | zero => simpa using (mul_nonneg (by norm_num : (0:ℝ)≤2) hq)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hh : (∑ j∈range n,q^(j+1+1)) = q*(∑ j∈range n,q^(j+1)) := by simp [pow_succ,Finset.mul_sum,mul_comm]
    rw [hh]
    simp only [Nat.zero_add,pow_one]
    have H := mul_le_mul_of_nonneg_left ih hq
    nlinarith [mul_nonneg hq (show 0≤1-2*q by linarith)]

theorem quasimode_close_to_threshold (J : D→ₗ[ℝ] H)
    (u : ℕ→D) {z G M : ℝ} (hz : 0≤z) (hG : 0≤G) (hM : 0≤M)
    (hsmall:z*G≤1/2) (n : ℕ) (hnorm : ∀ j≤n,‖J (u j)‖≤M*G^j) :
    ‖J (Quasimode.U u z n)-J (u 0)‖≤2*M*(z*G) := by
  rw [mappedQuasimode,Quasimode.U,Finset.sum_range_succ']
  simp only [pow_zero,one_smul,Function.comp_apply,add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun j=>M*(z*G)^(j+1)) ?_).trans ?_)
  · intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hnorm _ (by have := Finset.mem_range.mp hj; omega)) (by positivity)).trans_eq
      (show z^(j+1)*(M*G^(j+1))=M*(z*G)^(j+1) by rw [mul_pow]; ring)
  · rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (positive_power_sum_le (z*G) (by positivity) hsmall n) hM).trans_eq (by ring)

end CriticalChargeGevrey
