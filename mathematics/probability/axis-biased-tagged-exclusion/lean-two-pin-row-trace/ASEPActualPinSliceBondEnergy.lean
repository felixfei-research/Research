import ASEPActualTwoPinL2Extension
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def pinSlice (z:Site) (h:Finset Site→ℂ) (A:Finset Site) : ℂ := if z∈A then 0 else h (insert z A)

def bondGrad (n:ℕ) (h:Finset Site→ℂ) (x y:Site) (A:Finset Site) : ℝ≥0∞ :=
  if A.card=n then ENNReal.ofReal (‖h A-h (swapSet x y A)‖^2) else 0

def bondEnergy (n:ℕ) (h:Finset Site→ℂ) (x y:Site) : ℝ≥0∞ := ∑' A, bondGrad n h x y A

theorem swap_insert (x y z:Site) (A:Finset Site) (hzx:z≠x) (hzy:z≠y) :
    swapSet x y (insert z A)=insert z (swapSet x y A) := by
  rw [swapSet,Finset.map_insert]
  simp [Equiv.swap_apply_of_ne_of_ne hzx hzy,swapSet]

theorem swapSet_symm (x y:Site) (A:Finset Site) : swapSet x y A=swapSet y x A := by
  simp [swapSet,Equiv.swap_comm]

theorem swapSet_fixed_of_both (x y:Site) (A:Finset Site) (h:x∈A↔y∈A) : swapSet x y A=A := by
  ext z
  rw [swapSet_mem]
  by_cases hx:z=x
  · subst z; simpa using h.symm
  · by_cases hy:z=y
    · subst z; simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem insert_injective_away (z:Site) : Function.Injective (fun A:{A:Finset Site//z∉A}=>insert z A.1) := by
  intro A B he
  apply Subtype.ext
  have hh:=congrArg (fun C:Finset Site=>C.erase z) he
  simpa [Finset.erase_insert A.2,Finset.erase_insert B.2] using hh

theorem nonincident_energy (n:ℕ) (h:Finset Site→ℂ) (x y z:Site) (hzx:z≠x) (hzy:z≠y) :
    bondEnergy n (pinSlice z h) x y≤bondEnergy (n+1) h x y := by
  classical
  let S : Set (Finset Site):={A|z∉A}
  have hs : Function.support (bondGrad n (pinSlice z h) x y) ⊆ S := by
    intro A ha
    by_contra hz
    have hzA:z∈A:=by simpa [S] using hz
    have hzB:z∈swapSet x y A:=(swapSet_mem _ _ _ _).mpr (by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy])
    exact ha (by simp [bondGrad,pinSlice,hzA,hzB])
  unfold bondEnergy
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away z) (bondGrad (n+1) h x y))
  apply ENNReal.tsum_le_tsum;intro A
  have hzA:z∉A.1:=A.2
  have hzB:z∉swapSet x y A.1:=by rwa [swapSet_mem,Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hc: (insert z A.1).card=A.1.card+1:=Finset.card_insert_of_not_mem hzA
  simp [bondGrad,pinSlice,hzA,hzB,hc,swap_insert x y z A.1 hzx hzy]

def incidentPart (n:ℕ) (h:Finset Site→ℂ) (z y:Site) (A:Finset Site) : ℝ≥0∞ :=
  if A.card=n ∧ z∉A ∧ y∈A then ENNReal.ofReal (‖h (insert z A)‖^2) else 0

theorem incidentPointwise (n:ℕ) (h:Finset Site→ℂ) (z y:Site) (hzy:z≠y) (A:Finset Site) :
    bondGrad n (pinSlice z h) z y A = incidentPart n h z y A + incidentPart n h z y (swapSet z y A) := by
  classical
  have hzB : z∈swapSet z y A↔y∈A:=by simp [swapSet_mem]
  have hyB : y∈swapSet z y A↔z∈A:=by simp [swapSet_mem]
  have hc:=swapSet_card z y A
  by_cases hz:z∈A <;> by_cases hy:y∈A
  · simp [bondGrad,incidentPart,pinSlice,hz,hy,hzB,hyB,hc]
  · simp [bondGrad,incidentPart,pinSlice,hz,hy,hzB,hyB,hc,norm_neg]
  · simp [bondGrad,incidentPart,pinSlice,hz,hy,hzB,hyB,hc]
  · have hf:=swapSet_fixed_of_both z y A (by simp [hz,hy])
    simp [bondGrad,incidentPart,pinSlice,hz,hy,hzB,hyB,hc,hf]

theorem incidentPart_le_pin (n:ℕ) (h:Finset Site→ℂ) (z y:Site) :
    (∑' A,incidentPart n h z y A)≤complexPinMass (n+1) h z y := by
  classical
  let S:Set (Finset Site):={A|z∉A}
  have hs:Function.support (incidentPart n h z y)⊆S:=by
    intro A ha; by_contra hz
    have hzA:z∈A:=by simpa [S] using hz
    exact ha (by simp [incidentPart,hzA])
  rw [←tsum_subtype_eq_of_support_subset hs]
  unfold complexPinMass
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away z) _)
  apply ENNReal.tsum_le_tsum;intro A
  have hzA:z∉A.1:=A.2
  unfold incidentPart
  simp only [hzA,not_false_eq_true,true_and,Finset.card_insert_of_not_mem hzA,Nat.add_right_cancel_iff,Finset.mem_insert, true_or]
  split_ifs <;> simp_all

theorem incident_energy (n:ℕ) (h:Finset Site→ℂ) (z y:Site) (hzy:z≠y) :
    bondEnergy n (pinSlice z h) z y≤2*complexPinMass (n+1) h z y := by
  unfold bondEnergy
  simp_rw [incidentPointwise n h z y hzy]
  rw [ENNReal.tsum_add]
  let e:Finset Site≃Finset Site:={toFun:=swapSet z y,invFun:=swapSet z y,left_inv:=swapSet_inv z y,right_inv:=swapSet_inv z y}
  change (∑' A,incidentPart n h z y A)+(∑' A,incidentPart n h z y (e A))≤_
  rw [Equiv.tsum_eq e]
  rw [two_mul]
  gcongr <;> exact incidentPart_le_pin n h z y

#print axioms nonincident_energy
#print axioms incident_energy
end
end ASEPTwoPin
