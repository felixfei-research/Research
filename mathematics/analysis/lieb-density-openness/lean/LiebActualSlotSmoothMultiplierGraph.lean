import LiebActualCompactAllSlotMultiplier

/-! Actual smooth scalar factor on a single particle coordinate and
its exact Cartesian derivative on the whole physical configuration. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))

def actualSlotMultiplier (q : E→ℝ) (j:J) (x:X) := q (x j)
def actualSlotMultiplierJet (dq : Fin (d+1)→E→ℝ) (j:J) (i:I) (x:X) :=
  if i.1=j then dq i.2 (x j) else 0

theorem actual_slot_multiplier_cartesian_derivative (q : E→ℝ) (dq : Fin (d+1)→E→ℝ)
    (hd : ∀ l z t,HasDerivAt (fun a=>q (l.insertNth a z)) (dq l (l.insertNth t z)) t)
    (j : J) (i:I) Y z t :
    HasDerivAt (fun a=>actualSlotMultiplier q j (i.1.insertNth (i.2.insertNth a z) Y))
      (actualSlotMultiplierJet dq j i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  by_cases h : i.1=j
  · subst j
    simpa only [actualSlotMultiplier,actualSlotMultiplierJet,Fin.insertNth_apply_same,if_pos rfl] using hd i.2 z t
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    rw [←hk]
    simpa only [actualSlotMultiplier,actualSlotMultiplierJet,Fin.insertNth_apply_succAbove,
      if_neg (Ne.symm (Fin.succAbove_ne _ _))] using (hasDerivAt_const t (q (Y k)))

theorem actual_slot_smooth_Dirichlet_multiplier (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F)
    (q : E→ℝ) (dq : Fin (d+1)→E→ℝ) (j : J)
    (hq : Continuous q) (hdq : ∀ l,Continuous (dq l))
    (hd : ∀ l z t,HasDerivAt (fun a=>q (l.insertNth a z)) (dq l (l.insertNth t z)) t)
    (C L : ℝ) (hC : 0≤C) (hL : 0≤L) (hb : ∀ x,‖q x‖≤C) (hdb : ∀ l x,‖dq l x‖≤L) :
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • F.value x)
      (fun i x=>q (x j) • F.jet i x+actualSlotMultiplierJet dq j i x • F.value x) := by
  let G := F.smulFunction (actualSlotMultiplier q j) (actualSlotMultiplierJet dq j)
    (hq.comp (continuous_apply j)) (by
      intro i
      unfold actualSlotMultiplierJet
      split
      · exact (hdq i.2).comp (continuous_apply j)
      · exact continuous_const)
    (actual_slot_multiplier_cartesian_derivative q dq hd j) C L hC hL (fun x=>hb _) (by
      intro i x
      unfold actualSlotMultiplierJet
      split
      · exact hdb _ _
      · simpa using hL)
  refine ⟨G,rfl,rfl,?_⟩
  intro n
  obtain ⟨S,hS,hSub,hZ⟩ := hF n
  refine ⟨S,hS,hSub,?_⟩
  intro x hx
  exact ⟨by simp [G,ActualPhysicalConfigApprox.smulFunction,(hZ x hx).1],
    fun i=>by simp [G,ActualPhysicalConfigApprox.smulFunction,(hZ x hx).1,(hZ x hx).2 i]⟩
#print axioms actual_slot_multiplier_cartesian_derivative
#print axioms actual_slot_smooth_Dirichlet_multiplier
end LiebFiniteSpinSewing
