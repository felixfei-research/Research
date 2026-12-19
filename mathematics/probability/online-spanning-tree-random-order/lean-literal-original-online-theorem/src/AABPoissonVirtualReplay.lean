import AABPoissonVirtualRates
import AABActualVirtualReplay
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

def poissonClockKey {n : ℕ} (z : CheapPhysicalOffer n) :
    ℝ ×ₗ (Fin (Fintype.card (CompleteEdge n)) ×ₗ ℝ) :=
  toLex (z.1,toLex (Fintype.equivFin _ z.2.1,z.2.2))

theorem poissonClockKey_injective {n : ℕ} :
    Function.Injective (poissonClockKey (n:=n)) := by
  intro x y h
  obtain ⟨a,e,p⟩ := x
  obtain ⟨b,f,q⟩ := y
  unfold poissonClockKey at h
  have H := toLex.injective h
  obtain ⟨ha,hL⟩ := Prod.mk.inj H
  obtain ⟨he,hp⟩ := Prod.mk.inj (toLex.injective hL)
  exact Prod.ext ha (Prod.ext ((Fintype.equivFin _).injective he) hp)

def poissonChronoLe {n : ℕ} (z y : CheapPhysicalOffer n) : Prop :=
  poissonClockKey z ≤ poissonClockKey y

instance {n : ℕ} : IsTotal (CheapPhysicalOffer n) poissonChronoLe :=
  ⟨fun x y => le_total (poissonClockKey x) (poissonClockKey y)⟩
instance {n : ℕ} : IsTrans (CheapPhysicalOffer n) poissonChronoLe :=
  ⟨fun _ _ _ h g => le_trans h g⟩
instance {n : ℕ} : IsAntisymm (CheapPhysicalOffer n) poissonChronoLe :=
  ⟨fun _ _ h g => poissonClockKey_injective (le_antisymm h g)⟩

def poissonChronologicalOffers {n : ℕ} (S : Finset (CheapPhysicalOffer n)) : List (CheapPhysicalOffer n) :=
  S.sort poissonChronoLe

theorem poisson_chrono_le_clock {n : ℕ} {x y : CheapPhysicalOffer n}
    (h : poissonChronoLe x y) : x.1≤y.1 := by
  rcases Prod.Lex.toLex_le_toLex.mp h with h|h
  · exact h.le
  · exact h.1.le

theorem poisson_chrono_filter {n : ℕ} (S : Finset (CheapPhysicalOffer n)) (a : ℝ) :
    poissonChronologicalOffers (S.filter (fun x => x.1<a)) =
      (poissonChronologicalOffers S).filter (fun x => x.1<a) := by
  have hn : ((poissonChronologicalOffers S).filter (fun x => x.1<a)).Nodup :=
    (Finset.sort_nodup poissonChronoLe S).filter _
  have hs : ((poissonChronologicalOffers S).filter (fun x => x.1<a)).Sorted poissonChronoLe :=
    (Finset.sort_sorted poissonChronoLe S).filter _
  have he : ((poissonChronologicalOffers S).filter (fun x => x.1<a)).toFinset =
      S.filter (fun x => x.1<a) := by
    ext z
    simp [poissonChronologicalOffers,List.mem_filter,and_comm]
  have H := (List.toFinset_sort poissonChronoLe hn).mpr hs
  rw [he] at H
  exact H

def PoissonVirtualRule (n : ℕ) := CheapPhysicalOffer n → Finset (CheapPhysicalOffer n) →
  VirtualPartition n → Bool

def poissonVirtualStep {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (b : VirtualPartition n) (z : CheapPhysicalOffer n) :
    VirtualPartition n :=
  if A z (S.filter (fun w => w.1<z.1)) b then
    virtualMerge b K (b z.2.1.val.1) (b z.2.1.val.2)
  else b

def actualPoissonVirtualReplay {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) : VirtualPartition n :=
  (poissonChronologicalOffers S).foldl (poissonVirtualStep K A S) (initialPartition n)

theorem poisson_virtual_step_causal {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (b : VirtualPartition n) {z : CheapPhysicalOffer n}
    {a : ℝ} (hz : z.1≤a) :
    poissonVirtualStep K A (S.filter (fun w => w.1<a)) b z =
      poissonVirtualStep K A S b z := by
  have he : (S.filter (fun w => w.1<a)).filter (fun w => w.1<z.1) =
      S.filter (fun w => w.1<z.1) := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun H => ⟨H.1.1,H.2⟩,fun H => ⟨⟨H.1,H.2.trans_le hz⟩,H.2⟩⟩
  simp [poissonVirtualStep,he]

theorem actualPoissonVirtualReplay_strict_prefix {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (a : ℝ) :
    actualPoissonVirtualReplay K A (S.filter (fun w => w.1<a)) =
      ((poissonChronologicalOffers S).filter (fun w => w.1<a)).foldl
        (poissonVirtualStep K A S) (initialPartition n) := by
  unfold actualPoissonVirtualReplay
  rw [poisson_chrono_filter]
  have H (L : List (CheapPhysicalOffer n)) (b : VirtualPartition n) (hL : ∀ z∈L,z.1<a) :
      L.foldl (poissonVirtualStep K A (S.filter (fun w => w.1<a))) b =
        L.foldl (poissonVirtualStep K A S) b := by
    induction L generalizing b with
    | nil => rfl
    | cons z L ih =>
      simp only [List.foldl_cons]
      rw [poisson_virtual_step_causal K A S b (hL z (List.mem_cons_self ..)).le]
      exact ih _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
  exact H _ _ (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)

theorem actualPoissonVirtualReplay_valid {n : ℕ} (K : ℕ) (hK : 1≤K) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) : validVirtual (actualPoissonVirtualReplay K A S) K := by
  have H (L : List (CheapPhysicalOffer n)) (b : VirtualPartition n) (hb : validVirtual b K) :
      validVirtual (L.foldl (poissonVirtualStep K A S) b) K := by
    induction L generalizing b with
    | nil => exact hb
    | cons z L ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold poissonVirtualStep
      split
      · exact validVirtual_merge b K _ _ hb (actualMergeLabels_positive b _) (actualMergeLabels_positive b _)
      · exact hb
  exact H _ _ (validVirtual_initial n K hK)

#print axioms actualPoissonVirtualReplay_strict_prefix
#print axioms actualPoissonVirtualReplay_valid
end AABFluid
