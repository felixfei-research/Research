import XYFourier
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

def FourierPos {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ (J : Type) (fJ : Fintype J) (c : J → ℝ) (k : J → Fin n → ℤ),
    (∀ j, 0 ≤ c j) ∧ ∀ θ, f θ = ∑ j, (c j : ℂ) * character (k j) θ

lemma fourier_single {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (k : Fin n → ℤ) :
    FourierPos (fun θ => (c:ℂ) * character k θ) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => k, fun _ => hc, ?_⟩
  simp

lemma FourierPos.add {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : FourierPos f) (hg : FourierPos g) : FourierPos (fun θ => f θ+g θ) := by
  obtain ⟨J,fJ,c,k,hc,hf⟩ := hf
  obtain ⟨L,fL,d,l,hd,hg⟩ := hg
  letI := fJ
  letI := fL
  refine ⟨J ⊕ L, inferInstance, Sum.elim c d, Sum.elim k l, ?_, ?_⟩
  · intro j; cases j <;> simp [hc,hd]
  · intro θ
    dsimp only
    rw [Fintype.sum_sum_type,hf,hg]
    rfl

lemma FourierPos.mul {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : FourierPos f) (hg : FourierPos g) : FourierPos (fun θ => f θ*g θ) := by
  obtain ⟨J,fJ,c,k,hc,hf⟩ := hf
  obtain ⟨L,fL,d,l,hd,hg⟩ := hg
  letI := fJ
  letI := fL
  refine ⟨J × L, inferInstance, fun p => c p.1*d p.2, fun p => k p.1 + l p.2,
    fun p => mul_nonneg (hc _) (hd _), ?_⟩
  intro θ
  dsimp only
  rw [Fintype.sum_prod_type,hf,hg,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, ← character_mul]
  ring

lemma character_zero {n : ℕ} (θ : Fin n → ℝ) : character (0 : Fin n → ℤ) θ = 1 := by
  simp [character,character1]

lemma fourier_const {n : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    FourierPos (n := n) (fun _ => (c:ℂ)) := by
  simpa only [character_zero,mul_one] using fourier_single c hc (0 : Fin n → ℤ)

lemma fourier_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℂ)
    (h : ∀ i ∈ s, FourierPos (f i)) : FourierPos (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fourier_const (n:=n) 0 le_rfl
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma fourier_pow {n : ℕ} {f : (Fin n → ℝ) → ℂ} (h : FourierPos f) (m : ℕ) :
    FourierPos (fun θ => f θ ^ m) := by
  induction m with
  | zero => simpa using fourier_const (n:=n) 1 zero_le_one
  | succ m ih => simpa only [pow_succ] using ih.mul h

lemma character_continuous {n : ℕ} (k : Fin n → ℤ) : Continuous (character k) := by
  unfold character character1
  fun_prop

theorem FourierPos.integral_re_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℂ} (h : FourierPos f) :
    0 ≤ (∫ θ, f θ ∂angleProduct n).re := by
  obtain ⟨J,fJ,c,k,hc,hf⟩ := h
  simp_rw [hf]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (character_integral_re_nonnegative (k i))
  · intro i _
    exact (continuous_integrable_angle (character_continuous (k i))).const_mul (c i : ℂ)

#print axioms FourierPos.integral_re_nonneg
end MarginalXY
