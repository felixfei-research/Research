import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
open scoped BigOperators
namespace Quasimode
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def U (u : ℕ → M) (z : R) (n : ℕ) := ∑ j ∈ Finset.range (n+1), z^j • u j
def Λ (e : ℕ → R) (z : R) (n : ℕ) := ∑ k ∈ Finset.range n, z^(k+1)*e (k+1)
def pairs (n : ℕ) := Finset.range n ×ˢ Finset.range (n+1)
def term (u : ℕ → M) (e : ℕ → R) (z : R) (p : ℕ × ℕ) :=
  (z^(p.1+1+p.2)*e (p.1+1)) • u p.2

theorem convolution_low (u : ℕ → M) (e : ℕ → R) (z : R) (n : ℕ) :
    (∑ j ∈ Finset.range n, z^(j+1) •
      (∑ k ∈ Finset.range (j+1), e (k+1) • u (j-k))) =
      ∑ p ∈ (pairs n).filter (fun p => p.1+p.2<n), term u e z p := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (p.snd,p.fst-p.snd)) ?_ ?_ ?_ ?_
  · rintro ⟨j,k⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_range] at hk
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    change (k<n ∧ j-k<n+1) ∧ k+(j-k)<n
    omega
  · rintro ⟨j,k⟩ h₁ ⟨j',k'⟩ h₂ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have hk : k=k' := congrArg Prod.fst hp
    have hj : j-k=j'-k' := congrArg Prod.snd hp
    have hj' : j=j' := by omega
    subst j'
    subst k'
    rfl
  · rintro ⟨k,l⟩ hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨k+l,k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      change k+l<n ∧ k<k+l+1
      omega
    · change (k,k+l-k)=(k,l)
      congr 1
      omega
  · rintro ⟨j,k⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_range] at hk
    have hex : k+1+(j-k)=j+1 := by omega
    simp [term, smul_smul, hex]

theorem convolution_full (u : ℕ → M) (e : ℕ → R) (z : R) (n : ℕ) :
    Λ e z n • U u z n = ∑ p ∈ pairs n, term u e z p := by
  unfold Λ U pairs
  rw [Finset.sum_smul,Finset.sum_product]
  simp_rw [Finset.smul_sum, term, smul_smul, pow_add]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem recurrence_sum (A W : M →ₗ[R] M) (u : ℕ → M) (e : ℕ → R) (z : R) (n : ℕ)
    (hA : A (u 0)=0)
    (hrec : ∀ j<n, A (u (j+1))+W (u j) =
      ∑ k ∈ Finset.range (j+1), e (k+1) • u (j-k)) :
    A (U u z n)+z • W (U u z n) =
      (∑ p ∈ (pairs n).filter (fun p => p.1+p.2<n), term u e z p) +
      z^(n+1) • W (u n) := by
  unfold U
  simp only [map_sum,map_smul]
  rw [Finset.sum_range_succ',Finset.sum_range_succ (f := fun j => z^j • W (u j))]
  simp only [pow_zero,one_smul,hA,add_zero,smul_add,Finset.smul_sum,smul_smul]
  rw [show z*z^n=z^(n+1) by rw [pow_succ,mul_comm], ← add_assoc, ← Finset.sum_add_distrib]
  rw [← convolution_low u e z n]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show z*z^j=z^(j+1) by rw [pow_succ,mul_comm],← smul_add,hrec j (Finset.mem_range.mp hj)]

theorem exact_residual (A W : M →ₗ[R] M) (u : ℕ → M) (e : ℕ → R) (z : R) (n : ℕ)
    (hA : A (u 0)=0)
    (hrec : ∀ j<n, A (u (j+1))+W (u j) =
      ∑ k ∈ Finset.range (j+1), e (k+1) • u (j-k)) :
    A (U u z n)+z • W (U u z n)-Λ e z n • U u z n =
      z^(n+1) • W (u n) -
        ∑ p ∈ (pairs n).filter (fun p => n<p.1+1+p.2), term u e z p := by
  rw [recurrence_sum A W u e z n hA hrec,convolution_full]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (pairs n) (fun p => p.1+p.2<n) (term u e z)
  have hf : (pairs n).filter (fun p => ¬p.1+p.2<n) =
      (pairs n).filter (fun p => n<p.1+1+p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm,hn⟩; exact ⟨hm,by omega⟩
    · rintro ⟨hm,hn⟩; exact ⟨hm,by omega⟩
  rw [hf] at hpart
  rw [← hpart]
  abel
#print axioms exact_residual
end Quasimode
