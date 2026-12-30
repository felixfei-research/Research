import ASEP1DLabGeneralSwapEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labPathDistances (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):ℤ→List ℤ→List ℝ
  | _,[]=>[]
  | u,z::l=>labEdgeDistance ρ hρ hρ1 F u z::labPathDistances ρ hρ hρ1 F (u+z) l
theorem labPathDistances_length (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u:ℤ) (l:List ℤ):
    (labPathDistances ρ hρ hρ1 F u l).length=l.length:=by induction l generalizing u with | nil=>rfl | cons z l ih=>simp [labPathDistances,ih]
theorem labPathDistances_sum_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u:ℤ) (l:List ℤ):
    0≤(labPathDistances ρ hρ hρ1 F u l).sum:=by
  induction l generalizing u with
  | nil=>simp [labPathDistances]
  | cons z l ih=>exact add_nonneg (labEdgeDistance_nonneg ρ hρ hρ1 F u z) (ih (u+z))
theorem labSwapDistance_word (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u:ℤ) (l:List ℤ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap u (u+l.sum))≤2*(labPathDistances ρ hρ hρ1 F u l).sum:=by
  induction l generalizing u with
  | nil=>
    simp only [List.sum_nil,add_zero,Equiv.swap_self,labPathDistances,mul_zero]
    unfold linePermDistance
    have H:lineCylinderPerm F (Equiv.refl ℤ)=F:=by apply Subtype.ext;rfl
    rw [H,sub_self,map_zero,norm_zero]
  | cons z l ih=>
    let v:=u+z
    let w:=v+l.sum
    have h0:0≤(labPathDistances ρ hρ hρ1 F v l).sum:=labPathDistances_sum_nonneg ρ hρ hρ1 F v l
    have hSwap:(u+(z::l).sum)=w:=by simp [w,v,List.sum_cons,add_assoc]
    rw [hSwap]
    change linePermDistance ρ hρ hρ1 F (Equiv.swap u w)≤2*(labEdgeDistance ρ hρ hρ1 F u z+(labPathDistances ρ hρ hρ1 F v l).sum)
    by_cases hw:w=u
    · rw [hw,Equiv.swap_self]
      have h:linePermDistance ρ hρ hρ1 F (Equiv.refl ℤ)=0:=by
        unfold linePermDistance
        have H:lineCylinderPerm F (Equiv.refl ℤ)=F:=by apply Subtype.ext;rfl
        rw [H,sub_self,map_zero,norm_zero]
      rw [h]
      linarith [labEdgeDistance_nonneg ρ hρ hρ1 F u z]
    · by_cases hv:w=v
      · rw [hv]
        change labEdgeDistance ρ hρ hρ1 F u z≤_
        linarith [labEdgeDistance_nonneg ρ hρ hρ1 F u z]
      · have H:=Equiv.swap_mul_swap_mul_swap (x:=w) (y:=v) (z:=u) hv hw
        rw [←H]
        calc
          _≤linePermDistance ρ hρ hρ1 F (Equiv.swap v u*Equiv.swap w v)+linePermDistance ρ hρ hρ1 F (Equiv.swap v u):=linePermDistance_mul ..
          _≤(linePermDistance ρ hρ hρ1 F (Equiv.swap v u)+linePermDistance ρ hρ hρ1 F (Equiv.swap w v))+linePermDistance ρ hρ hρ1 F (Equiv.swap v u):=add_le_add (linePermDistance_mul ..) le_rfl
          _≤_:=by
            rw [Equiv.swap_comm v u,Equiv.swap_comm w v]
            change labEdgeDistance ρ hρ hρ1 F u z+linePermDistance ρ hρ hρ1 F (Equiv.swap v (v+l.sum))+labEdgeDistance ρ hρ hρ1 F u z≤_
            linarith [ih v]
theorem list_sumSq_le_length_sumSq (l:List ℝ):
    l.sum^2≤(l.length:ℝ)*(l.map (fun x=>x^2)).sum:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin l.length)) (fun _=> (1:ℝ)) l.get
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  have h1:l.sum=∑i:Fin l.length,l.get i:=by rw [←List.sum_ofFn,List.ofFn_get]
  have h2:(l.map (fun x=>x^2)).sum=∑i:Fin l.length,(l.get i)^2:=by
    rw [←List.sum_ofFn]
    change (l.map (fun x=>x^2)).sum=(List.ofFn ((fun x:ℝ=>x^2) ∘ l.get)).sum
    rw [←List.map_ofFn,List.ofFn_get]
  rw [h1,h2]
  exact H
theorem labSwapDistance_wordSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u:ℤ) (l:List ℤ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap u (u+l.sum))^2≤
      4*(l.length:ℝ)*((labPathDistances ρ hρ hρ1 F u l).map (fun x=>x^2)).sum:=by
  have H:=pow_le_pow_left₀ (show 0≤linePermDistance ρ hρ hρ1 F (Equiv.swap u (u+l.sum)) from norm_nonneg _) (labSwapDistance_word ρ hρ hρ1 F u l) 2
  have h:=list_sumSq_le_length_sumSq (labPathDistances ρ hρ hρ1 F u l)
  rw [labPathDistances_length] at h
  calc
    _≤_:=H
    _=4*(labPathDistances ρ hρ hρ1 F u l).sum^2:=by ring
    _≤4*((l.length:ℝ)*((labPathDistances ρ hρ hρ1 F u l).map (fun x=>x^2)).sum):=mul_le_mul_of_nonneg_left h (by norm_num)
    _=_:=by ring
#print axioms labPathDistances_length
#print axioms labPathDistances_sum_nonneg
#print axioms labSwapDistance_word
#print axioms list_sumSq_le_length_sumSq
#print axioms labSwapDistance_wordSq
end
end ASEP1D
