import ASEP1DLineArbitrarySwapEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def lineSwapWord (k:ℤ) (l:List ℤ):Equiv.Perm ℤ:=(l.map fun i=>Equiv.swap i (i+k)).prod
theorem lineSwapWord_outside (k:ℤ) (l:List ℤ) (x:ℤ)
    (h:∀i∈l,x≠i∧x≠i+k):lineSwapWord k l x=x:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    simp only [lineSwapWord,List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    rw [show (l.map fun i=>Equiv.swap i (i+k)).prod x=x from ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))]
    exact Equiv.swap_apply_of_ne_of_ne (h i (List.mem_cons_self ..)).1 (h i (List.mem_cons_self ..)).2
theorem lineSwapWord_translate (k:ℤ) (l:List ℤ) (hl:l.Nodup)
    (hDis:∀i∈l,∀j∈l,i+k≠j) (x:ℤ) (hx:x∈l):
    lineSwapWord k l x=x+k:=by
  induction l with
  | nil=>simp at hx
  | cons i l ih=>
    simp only [lineSwapWord,List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hx with he|hx
    · subst x
      have H:lineSwapWord k l i=i:=lineSwapWord_outside k l i (fun j hj=>⟨fun h=> (List.nodup_cons.mp hl).1 (h ▸ hj),fun h=>hDis j (List.mem_cons_of_mem _ hj) i (List.mem_cons_self ..) h.symm⟩)
      rw [show (l.map fun j=>Equiv.swap j (j+k)).prod i=i from H,Equiv.swap_apply_left]
    · have H:=ih (List.nodup_cons.mp hl).2 (fun a ha b hb=>hDis a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hx
      rw [show (l.map fun j=>Equiv.swap j (j+k)).prod x=x+k from H]
      exact Equiv.swap_apply_of_ne_of_ne (hDis x (List.mem_cons_of_mem _ hx) i (List.mem_cons_self ..)) (by
        intro h
        have he:x=i:=by omega
        exact (List.nodup_cons.mp hl).1 (he ▸ hx))
theorem lineSwapWord_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (c:ℝ) (hc:0≤c) (h:∀i:ℤ,linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+1))≤c)
    (k:ℤ) (l:List ℤ):
    linePermDistance ρ hρ hρ1 F (lineSwapWord k l)≤(l.length:ℝ)*(2*|k| *c):=by
  induction l with
  | nil=>
    have H:lineCylinderPerm F (lineSwapWord k [])=F:=by apply Subtype.ext;rfl
    simp [linePermDistance,H]
  | cons i l ih=>
    change linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+k)*lineSwapWord k l)≤_
    have H:=linePermDistance_swap_any ρ hρ hρ1 F c hc h i (i+k)
    rw [Int.cast_add,show (i:ℝ)+k-i=k by ring,←Int.cast_abs] at H
    calc
      _≤linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+k))+linePermDistance ρ hρ hρ1 F (lineSwapWord k l):=linePermDistance_mul ..
      _≤2*|k| *c+(l.length:ℝ)*(2*|k| *c):=add_le_add H ih
      _=_:=by simp;ring
#print axioms lineSwapWord_outside
#print axioms lineSwapWord_translate
#print axioms lineSwapWord_energy
end
end ASEP1D
