import FA1FFrontHealthyCesaro
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def refreshTerm (q : ℝ) (f : State → ℝ) (x : State) (i : ℕ) : ℝ :=
  if legal x i then q*(f (legalRefresh x i true)-f x)+
    (1-q)*(f (legalRefresh x i false)-f x) else 0

def markerLocal (j l : ℕ) (q : ℝ) (x : State) : ℝ :=
  ∑ p ∈ Finset.range l, refreshTerm q (healthyAfter j l) x (j+p)

lemma refresh_outside_healthyAfter (j l i : ℕ) (h : i < j ∨ j+l ≤ i)
    (x : State) (b : Bool) :
    healthyAfter j l (legalRefresh x i b)=healthyAfter j l x := by
  unfold healthyAfter
  have E : (fun k : Fin l=>legalRefresh x i b (j+k.val)) = (fun k : Fin l=>x (j+k.val)) := by
    funext k
    have hk := k.isLt
    have H : j+k.val≠i := by omega
    simp [legalRefresh,H]
  rw [E]

lemma markerLocal_exact (j l m : ℕ) (hm : j+l≤m) (q : ℝ) (x : State) :
    (∑ i ∈ Finset.range m,refreshTerm q (healthyAfter j l) x i)=markerLocal j l q x := by
  have E (i : ℕ) (h : i < j ∨ j+l ≤ i) : refreshTerm q (healthyAfter j l) x i=0 := by
    unfold refreshTerm
    rw [refresh_outside_healthyAfter j l i h,refresh_outside_healthyAfter j l i h]
    simp
  rw [show m=j+l+(m-(j+l)) by omega,Finset.sum_range_add,Finset.sum_range_add]
  unfold markerLocal
  have H1 : (∑ i ∈ Finset.range j,refreshTerm q (healthyAfter j l) x i)=0 :=
    Finset.sum_eq_zero (fun i hi=>E i (Or.inl (Finset.mem_range.mp hi)))
  have H2 : (∑ i ∈ Finset.range (m-(j+l)),refreshTerm q (healthyAfter j l) x (j+l+i))=0 :=
    Finset.sum_eq_zero (fun i _=>E (j+l+i) (Or.inr (by omega)))
  rw [H1,H2,zero_add,add_zero]

def remoteWindow {l : ℕ} (j : ℕ) (x : State) : FiniteState l :=
  fun k=>x (j+k.val)

lemma markerLocal_depends_window (j l : ℕ) (q : ℝ) (x y : State)
    (h : remoteWindow (l:=l+2) j x=remoteWindow (l:=l+2) j y) :
    markerLocal (j+1) l q x=markerLocal (j+1) l q y := by
  have HW (k : ℕ) (hk : k<l+2) : x (j+k)= y (j+k) :=
    congrFun h ⟨k,hk⟩
  have HV : healthyAfter (j+1) l x=healthyAfter (j+1) l y := by
    unfold healthyAfter
    have HH : (fun k : Fin l=>x (j+1+k.val))=(fun k : Fin l=>y (j+1+k.val)) := by
      funext k
      rw [show j+1+k.val=j+(k.val+1) by omega,HW _ (by have := k.isLt; omega)]
    rw [HH]
  unfold markerLocal
  apply Finset.sum_congr rfl
  intro p hp
  have hpl := Finset.mem_range.mp hp
  have Hlegal : legal x (j+1+p)=legal y (j+1+p) := by
    unfold legal
    rw [show j+1+p-1=j+p by omega,show j+1+p+1=j+(p+2) by omega,
      HW _ (by omega),HW _ (by omega)]
  have HR (v : Bool) : healthyAfter (j+1) l (legalRefresh x (j+1+p) v)=
      healthyAfter (j+1) l (legalRefresh y (j+1+p) v) := by
    unfold healthyAfter
    have EE : (fun k : Fin l=>legalRefresh x (j+1+p) v (j+1+k.val)) =
        (fun k : Fin l=>legalRefresh y (j+1+p) v (j+1+k.val)) := by
      funext k
      have Hx : x (j+1+k.val)=y (j+1+k.val) := by
        rw [show j+1+k.val=j+(k.val+1) by omega,HW _ (by have := k.isLt; omega)]
      simp only [legalRefresh,Hlegal,Hx]
    rw [EE]
  unfold refreshTerm
  rw [Hlegal,HR true,HR false,HV]

theorem markerLocal_window_exact (j l : ℕ) (q : ℝ) (x : State) :
    markerLocal (j+1) l q x=markerLocal 1 l q (extendState (l+2) (remoteWindow j x)) := by
  let y := extendState (l+2) (remoteWindow (l:=l+2) j x)
  have HW (k : ℕ) (hk : k<l+2) : x (j+k)=y k := by simp [y,extendState,hk,remoteWindow]
  have HV : healthyAfter (j+1) l x=healthyAfter 1 l y := by
    unfold healthyAfter
    have HH : (fun k : Fin l=>x (j+1+k.val))=(fun k : Fin l=>y (1+k.val)) := by
      funext k
      rw [show j+1+k.val=j+(1+k.val) by omega]
      exact HW _ (by have := k.isLt; omega)
    rw [HH]
  change _=markerLocal 1 l q y
  unfold markerLocal
  apply Finset.sum_congr rfl
  intro p hp
  have hp := Finset.mem_range.mp hp
  have HL : legal x (j+1+p)=legal y (1+p) := by
    unfold legal
    have E₁ : ((j+1+p)==0)=false := beq_eq_false_iff_ne.mpr (by omega)
    have E₂ : ((1+p)==0)=false := beq_eq_false_iff_ne.mpr (by omega)
    rw [E₁,E₂,show j+1+p-1=j+(1+p-1) by omega,show j+1+p+1=j+(1+p+1) by omega,
      HW _ (by omega),HW _ (by omega)]
  have HR (v : Bool) : healthyAfter (j+1) l (legalRefresh x (j+1+p) v)=
      healthyAfter 1 l (legalRefresh y (1+p) v) := by
    unfold healthyAfter
    have EE : (fun k : Fin l=>legalRefresh x (j+1+p) v (j+1+k.val)) =
        (fun k : Fin l=>legalRefresh y (1+p) v (1+k.val)) := by
      funext k
      have Hd : (j+1+k.val=j+1+p) ↔ (1+k.val=1+p) := by omega
      have Hx : x (j+1+k.val)=y (1+k.val) := by
        rw [show j+1+k.val=j+(1+k.val) by omega]
        exact HW _ (by have := k.isLt; omega)
      simp only [legalRefresh,HL,Hx,Hd]
    rw [EE]
  unfold refreshTerm
  rw [HL,HR true,HR false,HV]

#print axioms markerLocal_window_exact
end FA1FFront
