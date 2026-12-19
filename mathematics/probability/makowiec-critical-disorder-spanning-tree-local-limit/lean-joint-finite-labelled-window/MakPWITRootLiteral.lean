import MakFiniteStarLiteral
open Set Filter Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer

noncomputable def pwitChildCounts (g : PWVertex→ℕ→ℝ) (R : ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop) : ℕ :=
  (pw_cost_child_finite g [] R (arr [])).toFinset.card

theorem pwit_literal_degree (g : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop) :
    (pwitInc g b R hs arr []).card=pwitChildCounts g R arr := by
  classical
  let e : ℕ ↪ PWEdge := ⟨fun k => ([],k),fun _ _ h => congrArg Prod.snd h⟩
  have hMap : ((pw_cost_child_finite g [] R (arr [])).toFinset.map e) =
      pwitInc g b R hs arr [] := by
    ext x
    rw [Finset.mem_map,pwit_inc_mem]
    rcases x with ⟨u,k⟩
    by_cases h : u=[] <;> simp [e,pwHead,pwTail,h]
  unfold pwitChildCounts
  rw [←hMap,card_map]

def rootChildSet : Set PWEdge := {e | e.1=[]}

def rootChildEquiv : ℕ ≃ rootChildSet where
  toFun := fun k => ⟨([],k),rfl⟩
  invFun := fun p => p.val.2
  left_inv := fun _ => rfl
  right_inv := by
    intro ⟨⟨u,k⟩,h⟩
    apply Subtype.ext
    exact Prod.ext h.symm rfl

theorem pwit_literal_long_tail (g : PWVertex→ℕ→ℝ) (b R : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k)))) :
    incidentCost (pwNetwork g b hs)
      (fun e => ¬pwCost g e≤R ∧ pwHead e≠pwTail e) [] =
    ∑' k, if R<pwCost g ([],k) then ENNReal.ofReal (Real.exp (-b*pwCost g ([],k))) else 0 := by
  classical
  let f : PWEdge→ℝ≥0∞ := fun e => if R<pwCost g e then ENNReal.ofReal (Real.exp (-b*pwCost g e)) else 0
  change _ = ∑' k,f ([],k)
  have he := rootChildEquiv.tsum_eq (fun e => f e.val)
  change (∑' k,f ([],k)) = ∑' e : rootChildSet, f e.val at he
  rw [he,_root_.tsum_subtype]
  unfold incidentCost
  apply tsum_congr
  rintro ⟨u,k⟩
  have hn : pwHead (u,k)≠pwTail (u,k) :=
    fun h => (Nat.succ_ne_self u.length) ((congrArg List.length h).symm)
  by_cases hh : u=[]
  · simp [rootChildSet,f,Set.indicator,hh,pwNetwork,pwHead,pwTail,not_le]
  · simp [rootChildSet,f,Set.indicator,hh,pwNetwork,pwHead,pwTail,not_le]

end MakWindow
