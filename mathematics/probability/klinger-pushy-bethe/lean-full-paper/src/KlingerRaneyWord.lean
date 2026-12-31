import KlingerRaneyRotations

noncomputable section
open scoped BigOperators
namespace PushyBethe

def raneyWordPrefix {L : ℕ} (b : Fin L → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, if h : j<L then b ⟨j,h⟩ else 0

theorem raneyWordPrefix_succ {L : ℕ} (b : Fin L → ℤ) {n : ℕ} (hn : n<L) :
    raneyWordPrefix b (n+1)=raneyWordPrefix b n+b ⟨n,hn⟩ := by
  simp [raneyWordPrefix,Finset.sum_range_succ,hn]

theorem raneyWordPrefix_full {L : ℕ} (b : Fin L → ℤ) :
    raneyWordPrefix b L=∑ j, b j := by
  rw [raneyWordPrefix,Finset.sum_range]
  simp

def raneyExtend {L : ℕ} (b : Fin L → ℤ) (i : ℤ) : ℤ :=
  raneyWordPrefix b (i%(L:ℤ)).toNat+(i/(L:ℤ))*(∑ j,b j)

theorem raneyExtend_period {L : ℕ} (hL : 0<L) (b : Fin L → ℤ) (i : ℤ) :
    raneyExtend b (i+L)=raneyExtend b i+∑ j,b j := by
  have h : (L:ℤ)≠0 := by exact_mod_cast hL.ne'
  unfold raneyExtend
  rw [show i+(L:ℤ)=i+1*(L:ℤ) by ring,
    Int.add_mul_emod_self_right,mul_comm (1:ℤ) (L:ℤ),Int.add_mul_ediv_left _ _ h]
  ring

theorem raneyExtend_inside {L : ℕ} (b : Fin L → ℤ) {i : ℤ}
    (hi : 0 ≤ i ∧ i <(L:ℤ)) : raneyExtend b i=raneyWordPrefix b i.toNat := by
  unfold raneyExtend
  rw [Int.emod_eq_of_lt hi.1 hi.2,Int.ediv_eq_zero_of_lt hi.1 hi.2]
  simp

theorem raneyExtend_end {L : ℕ} (hL : 0<L) (b : Fin L → ℤ) :
    raneyExtend b (L:ℤ)=raneyWordPrefix b L := by
  have h := raneyExtend_period hL b 0
  have hz : raneyExtend b 0=0 := by
    rw [raneyExtend_inside b ⟨by omega,by exact_mod_cast hL⟩]
    simp [raneyWordPrefix]
  simpa [hz,raneyWordPrefix_full] using h

theorem raneyExtend_step_inside {L : ℕ} (hL : 0<L) (b : Fin L → ℤ)
    {i : ℤ} (hi : 0 ≤ i ∧ i <(L:ℤ)) :
    raneyExtend b (i+1)=raneyExtend b i+b ⟨i.toNat,by omega⟩ := by
  have h1 : i+1≤(L:ℤ) := by omega
  rw [raneyExtend_inside b hi]
  have h2 : (i+1).toNat=i.toNat+1 := by omega
  rcases lt_or_eq_of_le h1 with h|h
  · rw [raneyExtend_inside b ⟨by omega,h⟩,h2,raneyWordPrefix_succ b (by omega)]
  · rw [h,raneyExtend_end hL b]
    have h3 : L=i.toNat+1 := by omega
    calc
      _ = raneyWordPrefix b (i.toNat+1) := congrArg (raneyWordPrefix b) h3
      _ = _ := raneyWordPrefix_succ b (by omega)

theorem raneyExtend_step {L : ℕ} (hL : 0<L) (b : Fin L → ℤ)
    (hC : 0<∑ j,b j) (hb : ∀ j,b j≤1) (i : ℤ) :
    raneyExtend b (i+1)≤raneyExtend b i+1 := by
  have hLn : 0<(L:ℤ) := by exact_mod_cast hL
  have hLne : (L:ℤ)≠0 := hLn.ne'
  let r := i%(L:ℤ)
  let q := i/(L:ℤ)
  have hr : 0≤r ∧ r<(L:ℤ) := ⟨Int.emod_nonneg i hLne,Int.emod_lt_of_pos i hLn⟩
  have hi : i=r+q*(L:ℤ) := by
    dsimp [r,q]
    simpa [mul_comm] using (Int.emod_add_mul_ediv i (L:ℤ)).symm
  have hshift (t : ℤ) (k : ℤ) :
      raneyExtend b (t+k*(L:ℤ))=raneyExtend b t+k*(∑ j,b j) := by
    unfold raneyExtend
    rw [Int.add_mul_emod_self_right,mul_comm k (L:ℤ),Int.add_mul_ediv_left _ _ hLne]
    ring
  rw [hi,show r+q*(L:ℤ)+1=(r+1)+q*(L:ℤ) by ring,hshift,hshift]
  have hs := raneyExtend_step_inside hL b hr
  rw [hs]
  linarith [hb ⟨r.toNat,by omega⟩]

def wordRaneyPrefix {L : ℕ} (hL : 0<L) (b : Fin L → ℤ)
    (hC : 0<∑ j,b j) (hb : ∀ j,b j≤1) : RaneyPrefix where
  L := L
  C := ∑ j,b j
  Lpos := by exact_mod_cast hL
  Cpos := hC
  S := raneyExtend b
  period := raneyExtend_period hL b
  step := raneyExtend_step hL b hC hb

#print axioms raneyWordPrefix_full
#print axioms raneyExtend_period
#print axioms raneyExtend_step
#print axioms wordRaneyPrefix
end PushyBethe
