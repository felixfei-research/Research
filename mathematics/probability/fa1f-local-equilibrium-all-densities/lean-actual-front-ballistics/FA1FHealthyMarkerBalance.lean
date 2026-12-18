import FA1FHealthyMarkerLocal
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def markerWindowTest (l : ℕ) (q : ℝ) (v : FiniteState (l+2)) : ℝ :=
  markerLocal 1 l q (extendState (l+2) v)

lemma healthyMarker_eval_refresh {n : ℕ} {j l : ℕ} (hm : j+l≤n+1)
    (i : Fin (n+1)) (u : FiniteState n) (s b : Bool)
    (h : legal (extendState (n+1) (setBit i s u)) i.val = true) :
    healthyAfter j l (legalRefresh (extendState (n+1) (setBit i s u)) i.val b) =
      healthyAfter j l (extendState (n+1) (setBit i b u)) := by
  apply healthyAfter_prefix
  intro k hk
  have hi : k<n+1 := hk.trans_le hm
  have H := restrict_refresh_inside i u s b h
  have E := congrFun H ⟨k,hi⟩
  simpa [restrictState,extendState,hi] using E

lemma product_ref_balance_marker (l : ℕ) (q : ℝ) (p : Fin l) :
    (∑ v : FiniteState (l+2), prefixReference q v*
      refreshTerm q (healthyAfter 1 l) (extendState (l+2) v) (1+p.val))=0 := by
  let i : Fin (l+2) := ⟨1+p.val,by have := p.isLt; omega⟩
  change (∑ v : FiniteState (l+1+1), prefixReference q v*
      refreshTerm q (healthyAfter 1 l) (extendState (l+1+1) v) i.val)=0
  rw [sum_setBit i,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro u _
  unfold refreshTerm
  have hf : legal (extendState (l+2) (setBit i false u)) i.val=insideLegal i u := rfl
  have ht := insideLegal_true i u
  rw [hf,ht]
  by_cases H : insideLegal i u=true
  · rw [if_pos H,if_pos H]
    have hm : 1+l≤l+1+1 := by omega
    simp only [healthyMarker_eval_refresh hm i u true true (ht.trans H),
      healthyMarker_eval_refresh hm i u true false (ht.trans H),
      healthyMarker_eval_refresh hm i u false true (hf.trans H),
      healthyMarker_eval_refresh hm i u false false (hf.trans H),
      law_reference_setBit,proposalWeight,if_true,Bool.false_eq_true,if_false]
    ring
  · simp [H]

lemma product_ref_markerWindow_mean_zero (l : ℕ) (q : ℝ) :
    (∑ v : FiniteState (l+2), prefixReference q v*markerWindowTest l q v)=0 := by
  unfold markerWindowTest markerLocal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  exact product_ref_balance_marker l q ⟨p,Finset.mem_range.mp hp⟩

lemma markerWindow_healthy_zero (l : ℕ) (q : ℝ) :
    markerWindowTest l q (healthyBlock : FiniteState (l+2))=0 := by
  unfold markerWindowTest markerLocal
  apply Finset.sum_eq_zero
  intro p hp
  have H : extendState (l+2) (healthyBlock : FiniteState (l+2)) = fun _=>false := by
    funext i
    simp [extendState,healthyBlock]
  simp [H,refreshTerm,legal]

/-- The actual local window generator on the interior healthy marker has zero
mean under both reversible comparison components, and hence under their
literal mixture (2); no decorrelation statement is used. -/
theorem markerWindow_mixture_mean_zero (l : ℕ) (q w : ℝ) :
    (∑ v : FiniteState (l+2), remoteMixture q w v*markerWindowTest l q v)=0 := by
  classical
  let h : FiniteState (l+2) := healthyBlock
  have E := Finset.sum_erase_add (s:=Finset.univ)
    (fun v : FiniteState (l+2)=>remoteMixture q w v*markerWindowTest l q v) (Finset.mem_univ h)
  have EM := Finset.sum_erase_add (s:=Finset.univ)
    (fun v : FiniteState (l+2)=>prefixReference q v*markerWindowTest l q v) (Finset.mem_univ h)
  dsimp only at E EM
  have Eh : markerWindowTest l q h=0 := markerWindow_healthy_zero l q
  rw [Eh,mul_zero,add_zero,product_ref_markerWindow_mean_zero] at EM
  rw [← E,Eh,mul_zero,add_zero]
  have EE (v : FiniteState (l+2)) (hv : v∈Finset.univ.erase h) :
      remoteMixture q w v*markerWindowTest l q v =
      ((1-w)/(1-prefixReference q h))*(prefixReference q v*markerWindowTest l q v) := by
    unfold remoteMixture
    rw [if_neg (Finset.mem_erase.mp hv).1]
    ring
  rw [Finset.sum_congr rfl EE,← Finset.mul_sum,EM,mul_zero]

#print axioms markerWindow_mixture_mean_zero
end FA1FFront
