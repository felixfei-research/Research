import GroupedReconstruction

namespace ChenDokovic
open scoped BigOperators

def bitWeight {n : ℕ} (u : Fin n → Fin 2) : Fin (n+1) :=
  ⟨∑ i, (u i).val, Nat.lt_succ_of_le (calc
    ∑ i, (u i).val ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by have := (u i).isLt; omega
    _ = n := by simp)⟩

theorem bitProduct_eq_pow {n : ℕ} (a b : ℂ) (u : Fin n → Fin 2) :
    (∏ i, if u i = 0 then a else b) = a^(n-(bitWeight u).val)*b^(bitWeight u).val := by
  induction n with
  | zero => simp [bitWeight]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have hi := ih (fun i : Fin n => u i.succ)
    have hs : (bitWeight u).val = (u 0).val + (bitWeight (fun i : Fin n => u i.succ)).val := by
      exact Fin.sum_univ_succ (fun i => (u i).val)
    have hn : (bitWeight (fun i : Fin n => u i.succ)).val ≤ n := by
      have := (bitWeight (fun i : Fin n => u i.succ)).isLt
      omega
    rw [hi,hs]
    by_cases h : u 0 = 0
    · simp only [h,Fin.val_zero,zero_add,if_true]
      rw [show n+1-(bitWeight (fun i : Fin n => u i.succ)).val =
        (n-(bitWeight (fun i : Fin n => u i.succ)).val)+1 by omega,pow_succ]
      ring
    · have h1 : (u 0).val=1 := by
        have hh := (u 0).isLt
        have hh0 : (u 0).val ≠ 0 := fun e => h (Fin.ext e)
        omega
      rw [if_neg h,h1]
      rw [show n+1-(1+(bitWeight (fun i : Fin n => u i.succ)).val) =
        n-(bitWeight (fun i : Fin n => u i.succ)).val by omega,
        add_comm 1,pow_succ]
      ring

theorem symPower_bitWeight {n : ℕ} (a b : ℂ) (u : Fin n → Fin 2) :
    symPower n a b (bitWeight u) =
      weightBinomial n (bitWeight u) * (∏ i, if u i = 0 then a else b) := by
  rw [bitProduct_eq_pow]
  simp [symPower,weightBinomial,mul_assoc]

#print axioms bitProduct_eq_pow
#print axioms symPower_bitWeight

def groupedBitIndex (r : ℕ) (u : Fin r → Fin 2) (v : Fin (4-r) → Fin 2) :
    Fin (r+1) × Fin ((4-r)+1) := (bitWeight u,bitWeight v)

def splitTensorAmplitude (r : ℕ) (a b : ℂ)
    (u : Fin r → Fin 2) (v : Fin (4-r) → Fin 2) : ℂ :=
  (∏ i, if u i = 0 then a else b) * (∏ i, if v i = 0 then a else b)

noncomputable def splitTensorWeight (r : ℕ)
    (u : Fin r → Fin 2) (v : Fin (4-r) → Fin 2) : ℂ :=
  weightBinomial r (bitWeight u) * weightBinomial (4-r) (bitWeight v)

theorem grouped_amplitude_exact (r : ℕ) (a b : ℂ)
    (u : Fin r → Fin 2) (v : Fin (4-r) → Fin 2) :
    productVector (symPower r a b) (symPower (4-r) a b) (groupedBitIndex r u v) =
      splitTensorWeight r u v * splitTensorAmplitude r a b u v := by
  simp only [productVector,groupedBitIndex,symPower_bitWeight,splitTensorWeight,splitTensorAmplitude]
  ring

theorem grouped_projector_entry_exact (r : ℕ) (a b : ℂ)
    (u x : Fin r → Fin 2) (v y : Fin (4-r) → Fin 2) :
    groupedPowerProjector r a b (groupedBitIndex r u v) (groupedBitIndex r x y) /
        (splitTensorWeight r u v * (starRingEnd ℂ) (splitTensorWeight r x y)) =
      splitTensorAmplitude r a b u v * (starRingEnd ℂ) (splitTensorAmplitude r a b x y) := by
  have hn (u : Fin r → Fin 2) (v : Fin (4-r) → Fin 2) : splitTensorWeight r u v ≠ 0 :=
    mul_ne_zero (weightBinomial_ne_zero _ _) (weightBinomial_ne_zero _ _)
  have hden : splitTensorWeight r u v * (starRingEnd ℂ) (splitTensorWeight r x y) ≠ 0 :=
    mul_ne_zero (hn u v) (by simpa only [map_zero] using (starRingEnd ℂ).injective.ne (hn x y))
  apply (div_eq_iff hden).2
  simp only [groupedPowerProjector,rankOne,grouped_amplitude_exact,map_mul]
  ring

#print axioms grouped_projector_entry_exact
end ChenDokovic
