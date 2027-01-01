import RobinFiniteSubsequence
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1000000
theorem strictMono_nat_ge_id {f:ℕ→ℕ} (hf:StrictMono f) : ∀ n,n≤f n := by
  intro n
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self n)))
theorem countable_joint_subsequence (P : ℕ→(ℕ→ℕ)→Prop)
    (hStep : ∀ (k:ℕ) (φ:ℕ→ℕ),StrictMono φ→∃ ψ:ℕ→ℕ,StrictMono ψ ∧ P k (φ∘ψ))
    (hHer : ∀ (k:ℕ) (φ ψ:ℕ→ℕ),StrictMono ψ→P k φ→P k (φ∘ψ)) :
    ∃ θ:ℕ→ℕ,StrictMono θ ∧ ∀ k,P k (fun n=>θ (n+(k+1))) := by
  classical
  let F:= {f:ℕ→ℕ//StrictMono f}
  let next (k:ℕ) (φ:F):F:=
    ⟨φ.val∘(hStep k φ.val φ.property).choose,φ.property.comp (hStep k φ.val φ.property).choose_spec.1⟩
  let f : ℕ→F:=Nat.rec ⟨id,strictMono_id⟩ next
  have hEq (n:ℕ):f (n+1)=next n (f n):=rfl
  have hP (n:ℕ):P n (f (n+1)).val:=(hStep n (f n).val (f n).property).choose_spec.2
  have hFactor (k n:ℕ) (hkn:k≤n):∃ ψ:ℕ→ℕ,StrictMono ψ ∧ (f n).val=(f k).val∘ψ := by
    induction n,hkn using Nat.le_induction with
    | base=>exact ⟨id,strictMono_id,rfl⟩
    | succ n h ih=>
      obtain ⟨ψ,hψ,hE⟩:=ih
      let χ:ℕ→ℕ:=(hStep n (f n).val (f n).property).choose
      have hχ:StrictMono χ:=(hStep n (f n).val (f n).property).choose_spec.1
      refine ⟨ψ∘χ,hψ.comp hχ,?_⟩
      rw [hEq]
      change (f n).val∘χ=(f k).val∘(ψ∘χ)
      rw [hE];rfl
  let θ (n:ℕ):=(f n).val n
  have hθ:StrictMono θ:=strictMono_nat_of_lt_succ fun n=>by
    have H:=(f n).property (Nat.lt_succ_self n)
    let χ:ℕ→ℕ:=(hStep n (f n).val (f n).property).choose
    have hχ:StrictMono χ:=(hStep n (f n).val (f n).property).choose_spec.1
    change (f n).val n<(f (n+1)).val (n+1)
    rw [hEq]
    change _<(f n).val (χ (n+1))
    exact H.trans_le ((f n).property.monotone (strictMono_nat_ge_id hχ (n+1)))
  refine ⟨θ,hθ,fun k=>?_⟩
  have H (n:ℕ):∃ m:ℕ,θ (n+(k+1))=(f (k+1)).val m:=by
    obtain ⟨ψ,hψ,hE⟩:=hFactor (k+1) (n+(k+1)) (by omega)
    refine ⟨ψ (n+(k+1)),?_⟩
    change (f (n+(k+1))).val (n+(k+1))=_
    rw [hE];rfl
  choose m hm using H
  have hmS:StrictMono m:=by
    intro i j hij
    have H':=hθ (Nat.add_lt_add_right hij (k+1))
    change θ (i+(k+1))<θ (j+(k+1)) at H'
    rw [hm,hm] at H'
    exact ((f (k+1)).property.lt_iff_lt).mp H'
  have hE:(fun n=>θ (n+(k+1)))=(f (k+1)).val∘m:=funext hm
  rw [hE]
  exact hHer k _ _ hmS (hP k)
#print axioms strictMono_nat_ge_id
#print axioms countable_joint_subsequence
end RobinFull
