import MakSimpleIncidenceRow
import MakChartWalk
namespace MakWindow

theorem complete_joins {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b : ℝ) (i j : V) (e : Sym2 V) :
    joins (completeConductanceNetwork x b) i j e ↔ e=s(i,j) := by
  unfold joins
  change (e.out.1=i ∧ e.out.2=j ∨ e.out.2=i ∧ e.out.1=j) ↔ e=s(i,j)
  conv_rhs => rw [←e.out_eq]
  rw [Sym2.mk_eq_mk_iff]
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

theorem pw_head_tail_length (e : PWEdge) :
    (pwTail e).length=(pwHead e).length+1 := by
  simp [pwTail,pwHead]

theorem pw_edge_unique (e f : PWEdge) (i j : PWVertex)
    (he : pwHead e=i ∧ pwTail e=j ∨ pwTail e=i ∧ pwHead e=j)
    (hf : pwHead f=i ∧ pwTail f=j ∨ pwTail f=i ∧ pwHead f=j) : e=f := by
  rcases he with he|he <;> rcases hf with hf|hf
  · exact pw_tail_injective (he.2.trans hf.2.symm)
  · have h₁ := congrArg List.length (he.2.trans hf.2.symm)
    have h₂ := congrArg List.length (hf.1.trans he.1.symm)
    rw [pw_head_tail_length] at h₁ h₂
    omega
  · have h₁ := congrArg List.length (he.1.trans hf.1.symm)
    have h₂ := congrArg List.length (hf.2.trans he.2.symm)
    rw [pw_head_tail_length] at h₁ h₂
    omega
  · exact pw_tail_injective (he.1.trans hf.1.symm)

theorem pwitCostPatch_read (gaps : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Filter.Tendsto (fun k => pwCost gaps (v,k)) Filter.atTop Filter.atTop)
    (S : ℝ) (r : ℕ) (o i j : PWVertex) (e : PWEdge)
    (he : pwHead e=i ∧ pwTail e=j ∨ pwTail e=i ∧ pwHead e=j) :
    (pwitCostPatch gaps arr S r o).cost i j = pwCost gaps e := by
  classical
  let H : Prop := ∃ f : PWEdge,pwHead f=i ∧ pwTail f=j ∨ pwTail f=i ∧ pwHead f=j
  have hh : H := ⟨e,he⟩
  change (if h : H then pwCost gaps (Classical.choose h) else 0)=_
  rw [dif_pos hh, pw_edge_unique _ e i j (Classical.choose_spec hh) he]
end MakWindow
