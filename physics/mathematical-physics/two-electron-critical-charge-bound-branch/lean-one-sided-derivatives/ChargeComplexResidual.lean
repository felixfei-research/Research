import QuasimodeResidual
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators
namespace CriticalChargeJets
variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem mappedQuasimode (J : D →ₗ[ℂ] H) (u : ℕ→D) (z:ℂ) (n:ℕ) :
    J (Quasimode.U u z n) = Quasimode.U (J∘u) z n := by
  simp [Quasimode.U,Function.comp_def]

theorem true_domain_residual (J A W : D→ₗ[ℂ] H) (u : ℕ→D) (e : ℕ→ℂ) (z:ℂ) (n:ℕ)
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

theorem complex_residual_fixed_order (J A W : D→ₗ[ℂ] H) (u : ℕ→D) (e : ℕ→ℂ)
    (n : ℕ) (hA : A (u 0)=0)
    (hrec : ∀ j<n,A (u (j+1))+W (u j)=∑ k∈range (j+1),e (k+1) • J (u (j-k))) :
    ∃ C≥0, ∀ z : ℂ, ‖z‖≤1 →
       ‖A (Quasimode.U u z n)+z • W (Quasimode.U u z n)-
          Quasimode.Λ e z n • J (Quasimode.U u z n)‖ ≤ C*‖z‖^(n+1) := by
  let s := (Quasimode.pairs n).filter (fun p=>n<p.1+1+p.2)
  let B (p : ℕ×ℕ) := ‖e (p.1+1)‖*‖J (u p.2)‖
  refine ⟨‖W (u n)‖+∑ p∈s,B p,by dsimp [B]; positivity,?_⟩
  intro z hz
  rw [true_domain_residual J A W u e z n hA hrec]
  have hTerm (p : ℕ×ℕ) (hp : p∈s) :
      ‖Quasimode.term (J∘u) e z p‖ ≤ B p*‖z‖^(n+1) := by
    have hi := (Finset.mem_filter.1 hp).2
    simp only [Quasimode.term,norm_smul,norm_mul,norm_pow,Function.comp_apply,B]
    have hh := pow_le_pow_of_le_one (norm_nonneg z) hz (show n+1≤p.1+1+p.2 by omega)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right hh (show 0≤‖e (p.1+1)‖*‖J (u p.2)‖ by positivity)
  calc
    _ ≤ ‖z^(n+1) • W (u n)‖+‖∑ p∈s,Quasimode.term (J∘u) e z p‖ := norm_sub_le _ _
    _ ≤ ‖z‖^(n+1)*‖W (u n)‖+∑ p∈s,B p*‖z‖^(n+1) := by
      rw [norm_smul,norm_pow]
      exact add_le_add_left ((norm_sum_le ..).trans (Finset.sum_le_sum hTerm)) _
    _ = _ := by rw [← Finset.sum_mul]; ring
end CriticalChargeJets
