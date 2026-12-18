import EndoArea
open Set MeasureTheory
noncomputable section
namespace EndoSpray

def rectEigen (a b : ℝ) (w : ℕ × ℕ) : ℝ :=
  (a*(w.1+1))^2 + (b*(w.2+1))^2

def rectModes (a b v : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range ⌊Real.sqrt v/a⌋₊).sigma
    (fun i => Finset.range ⌊width a v (i+1)/b⌋₊) |>.map
      ⟨fun x => (x.1,x.2), by intro x y h; cases x; cases y; cases h; rfl⟩

theorem card_modes (a b v : ℝ) : (rectModes a b v).card = rectCount a b v := by
  simp [rectModes,rectCount,Finset.card_sigma]

theorem mem_rectModes {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℕ × ℕ) :
    w ∈ rectModes a b v ↔ rectEigen a b w ≤ v := by
  rcases w with ⟨i,j⟩
  have hpos : 0 < a*((i:ℝ)+1) := by positivity
  have hpos' : 0 < b*((j:ℝ)+1) := by positivity
  have H0 : ∀ {c : ℝ} {n : ℕ}, n < ⌊c⌋₊ ↔ (n:ℝ)+1 ≤ c := by
    intro c n
    by_cases hc : 0 ≤ c
    · rw [← Nat.succ_le_iff, Nat.le_floor_iff hc, Nat.cast_succ]
    · have h := lt_of_not_ge hc
      rw [Nat.floor_eq_zero.mpr (by linarith : c < 1)]
      simp only [Nat.not_lt_zero, false_iff]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have Hm : (i,j) ∈ rectModes a b v ↔
      i ∈ Finset.range ⌊Real.sqrt v/a⌋₊ ∧ j ∈ Finset.range ⌊width a v (i+1)/b⌋₊ := by
    simp [rectModes,Finset.mem_sigma]
  rw [Hm,Finset.mem_range,Finset.mem_range,H0,H0,le_div_iff₀ ha,le_div_iff₀ hb]
  simp only [width,rectEigen]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hv : 0 ≤ v := by
      by_contra! h; rw [Real.sqrt_eq_zero_of_nonpos h.le] at h₁
      nlinarith
    have huv : 0 ≤ v-(a*((i:ℝ)+1))^2 := by
      have hh := Real.sq_sqrt hv
      nlinarith [Real.sqrt_nonneg v]
    have ht := Real.sq_sqrt huv
    rw [mul_comm] at h₂
    nlinarith [Real.sqrt_nonneg (v-(a*((i:ℝ)+1))^2)]
  · intro h
    have hv : 0 ≤ v := by nlinarith
    have huv : 0 ≤ v-(a*((i:ℝ)+1))^2 := by nlinarith
    exact ⟨by have hh := Real.sq_sqrt hv; nlinarith [Real.sqrt_nonneg v],
      by have hh := Real.sq_sqrt huv; nlinarith [Real.sqrt_nonneg (v-(a*((i:ℝ)+1))^2)]⟩

theorem rectCount_tsum {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rectCount a b v : ℝ) = ∑' w : ℕ × ℕ, if rectEigen a b w ≤ v then (1:ℝ) else 0 := by
  classical
  rw [tsum_eq_sum (s:=rectModes a b v) (by
    intro w hw
    exact if_neg (mt (mem_rectModes ha hb w).mpr hw))]
  rw [← card_modes]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero]
  have H : ((rectModes a b v).filter fun x => rectEigen a b x ≤ v) = rectModes a b v :=
    Finset.filter_true_of_mem fun x hx => (mem_rectModes ha hb x).mp hx
  rw [H]
  simp
#print axioms rectCount_tsum
