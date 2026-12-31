import KlingerRaneyWord

noncomputable section
open scoped BigOperators
namespace PushyBethe

theorem raneyExtend_shift {L : ℕ} (hL : 0<L) (b : Fin L → ℤ) (i q : ℤ) :
    raneyExtend b (i+q*(L:ℤ))=raneyExtend b i+q*(∑ j,b j) := by
  have h : (L:ℤ)≠0 := by exact_mod_cast hL.ne'
  unfold raneyExtend
  rw [Int.add_mul_emod_self_right,mul_comm q (L:ℤ),Int.add_mul_ediv_left _ _ h]
  ring

def raneyIndex {L : ℕ} (hL : 0<L) (i : ℤ) : Fin L :=
  ⟨(i%(L:ℤ)).toNat, by
    have hLn : 0<(L:ℤ) := by exact_mod_cast hL
    have hh := Int.emod_lt_of_pos i hLn
    have hh' := Int.emod_nonneg i hLn.ne'
    omega⟩

theorem raneyExtend_step_exact {L : ℕ} (hL : 0<L) (b : Fin L → ℤ) (i : ℤ) :
    raneyExtend b (i+1)=raneyExtend b i+b (raneyIndex hL i) := by
  have hLn : 0<(L:ℤ) := by exact_mod_cast hL
  have hLne : (L:ℤ)≠0 := hLn.ne'
  let r := i%(L:ℤ)
  let q := i/(L:ℤ)
  have hr : 0≤r ∧ r<(L:ℤ) := ⟨Int.emod_nonneg i hLne,Int.emod_lt_of_pos i hLn⟩
  have hi : i=r+q*(L:ℤ) := by
    dsimp [r,q]
    simpa [mul_comm] using (Int.emod_add_mul_ediv i (L:ℤ)).symm
  conv_lhs => rw [hi,show r+q*(L:ℤ)+1=(r+1)+q*(L:ℤ) by ring,raneyExtend_shift hL]
  conv_rhs => lhs; rw [hi,raneyExtend_shift hL]
  rw [raneyExtend_step_inside hL b hr]
  change raneyExtend b r+b (raneyIndex hL i)+q*(∑ j,b j)=raneyExtend b r+q*(∑ j,b j)+b (raneyIndex hL i)
  ring

variable {L : ℕ} [NeZero L]

def raneyRotate (b : Fin L → ℤ) (i : Fin L) : Fin L → ℤ :=
  fun j => b (i+j)

theorem raney_rotate_sum (b : Fin L → ℤ) (i : Fin L) :
    (∑ j,raneyRotate b i j)=∑ j,b j := by
  exact Equiv.sum_comp (Equiv.addLeft i) b

theorem raneyIndex_add_fin (i j : Fin L) :
    raneyIndex (NeZero.pos L) ((i.val:ℤ)+j.val)=i+j := by
  apply Fin.ext
  change (((i.val:ℤ)+j.val)%(L:ℤ)).toNat=(i+j).val
  rw [←Int.natCast_add,←Int.natCast_mod,Int.toNat_natCast]
  rfl

theorem raney_rotate_prefix (b : Fin L → ℤ) (i : Fin L) {n : ℕ} (hn : n≤L) :
    raneyExtend b ((i.val:ℤ)+n)-raneyExtend b (i.val:ℤ)=raneyWordPrefix (raneyRotate b i) n := by
  induction n with
  | zero => simp [raneyWordPrefix]
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,raneyExtend_step_exact (NeZero.pos L)]
    rw [raneyWordPrefix_succ _ (show n<L by omega)]
    have he := ih (by omega)
    have hindex := raneyIndex_add_fin i ⟨n,by omega⟩
    change raneyIndex (NeZero.pos L) ((i.val:ℤ)+n)=i+⟨n,by omega⟩ at hindex
    rw [hindex]
    unfold raneyRotate at he ⊢
    linarith

def raneyPositive (b : Fin L → ℤ) : Prop :=
  ∀ n : ℕ, 0<n → n≤L → 0<raneyWordPrefix b n

theorem raneyGood_rotate_iff (b : Fin L → ℤ) (hC : 0<∑ j,b j) (hb : ∀ j,b j≤1)
    (i : Fin L) :
    (wordRaneyPrefix (NeZero.pos L) b hC hb).Good (i.val:ℤ) ↔
      raneyPositive (raneyRotate b i) := by
  constructor
  · intro h n hn hn'
    have hh := h ((i.val:ℤ)+n) (by omega) (by dsimp [wordRaneyPrefix]; omega)
    change raneyExtend b (i.val:ℤ)<raneyExtend b ((i.val:ℤ)+n) at hh
    have he := raney_rotate_prefix b i hn'
    omega
  · intro h j hj hj'
    let n := (j-(i.val:ℤ)).toNat
    have hn : 0<n := by dsimp [n]; omega
    have hn' : n≤L := by dsimp [n] at *; dsimp [wordRaneyPrefix] at hj'; omega
    have hh := h n hn hn'
    have he := raney_rotate_prefix b i hn'
    have hh' : (i.val:ℤ)+n=j := by dsimp [n]; omega
    rw [hh'] at he
    change raneyExtend b (i.val:ℤ)<raneyExtend b j
    omega

#print axioms raneyExtend_step_exact
#print axioms raney_rotate_sum
#print axioms raney_rotate_prefix
#print axioms raneyGood_rotate_iff
end PushyBethe
