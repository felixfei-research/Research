import FA1FRingChart
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine

def cyclicSites (m l : ℤ) : Finset ℤ := Finset.Ico l (l+m)
abbrev CyclicLayout (m l : ℤ) := ↥(cyclicSites m l) → Bool

lemma mem_cyclicSites {m l z : ℤ} : z∈cyclicSites m l ↔ l≤z ∧ z < l+m := by
  simp [cyclicSites]

def cyclicRep (m l : ℤ) (hm : 0<m) (j : ℤ) : (cyclicSites m l : Type) :=
  ⟨l+(j-l)%m, mem_cyclicSites.mpr
    ⟨by have := Int.emod_nonneg (j-l) hm.ne'; omega,
      by have := Int.emod_lt_of_pos (j-l) hm; omega⟩⟩

@[simp] lemma cyclicRep_of_mem {m l : ℤ} (hm : 0<m) (a : (cyclicSites m l : Type)) :
    cyclicRep m l hm a.val=a := by
  ext
  obtain ⟨A,B⟩ := mem_cyclicSites.mp a.property
  change l+(a.val-l)%m=a.val
  rw [Int.emod_eq_of_lt (by omega : 0≤a.val-l) (by omega : a.val-l<m)]
  omega

lemma cyclicRep_step {m l : ℤ} (hm : 0<m) (j k : ℤ) :
    cyclicRep m l hm ((cyclicRep m l hm j).val+k)=cyclicRep m l hm (j+k) := by
  ext
  change l+(l+(j-l)%m+k-l)%m=l+(j+k-l)%m
  rw [show l+(j-l)%m+k-l=(j-l)%m+k by ring,show j+k-l=j-l+k by ring]
  rw [Int.add_emod ((j-l)%m) k m,Int.emod_emod,←Int.add_emod]

def cyclicLift (m l : ℤ) (hm : 0<m) (x : CyclicLayout m l) : Layout :=
  fun j=>x (cyclicRep m l hm j)

def cyclicFiniteRefresh {m l : ℤ} (hm : 0<m) (a : (cyclicSites m l : Type)) (b : Bool)
    (x : CyclicLayout m l) : CyclicLayout m l := fun j =>
  if j=a then if x (cyclicRep m l hm (j.val-1)) || x (cyclicRep m l hm (j.val+1))
    then b else x j else x j

theorem cyclic_chart_is_finite_refresh {m l : ℤ} (hm : 0<m) (a : Ring)
    (x : CyclicLayout m l) :
    cyclicChartRefresh m l a (cyclicLift m l hm x) =
      cyclicLift m l hm (if h : a.1∈cyclicSites m l then cyclicFiniteRefresh hm ⟨a.1,h⟩ a.2 x else x) := by
  funext j
  by_cases ha : a.1∈cyclicSites m l
  · have E := mem_cyclicSites.mp ha
    rw [dif_pos ha]
    have hr : cyclicRep m l hm j = (⟨a.1,ha⟩ : (cyclicSites m l : Type)) ↔
        (j-l)%m=(a.1-l)%m := by
      have H := Int.emod_eq_of_lt (show 0≤a.1-l by omega) (show a.1-l<m by omega)
      simp only [H]
      constructor
      · intro h
        have K := congrArg Subtype.val h
        change l+(j-l)%m=a.1 at K
        omega
      · intro h
        apply Subtype.ext
        change l+(j-l)%m=a.1
        omega
    simp only [cyclicChartRefresh,E.1,E.2,true_and,cyclicLift,cyclicFiniteRefresh,hr]
    rw [sub_eq_add_neg ((cyclicRep m l hm j).val),cyclicRep_step hm j (-1),
      ←sub_eq_add_neg,cyclicRep_step hm j 1]
  · rw [dif_neg ha]
    have hn : ¬(l≤a.1 ∧ a.1<l+m ∧ (j-l)%m=(a.1-l)%m) :=
      fun ⟨h1,h2,_⟩=>ha (mem_cyclicSites.mpr ⟨h1,h2⟩)
    simp [cyclicChartRefresh,hn]

def cyclicFiniteRun {m l : ℤ} (hm : 0<m) : List Ring → CyclicLayout m l → CyclicLayout m l
  | [],x => x
  | a::as,x => cyclicFiniteRun hm as
      (if h : a.1∈cyclicSites m l then cyclicFiniteRefresh hm ⟨a.1,h⟩ a.2 x else x)

theorem actual_ring_run_exact {m l : ℤ} (hm : 0<m) (t : List Ring) (x : CyclicLayout m l) :
    runCyclicChart m l t (cyclicLift m l hm x) =
      cyclicLift m l hm (cyclicFiniteRun hm t x) := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih =>
    rw [runCyclicChart,cyclic_chart_is_finite_refresh,ih,cyclicFiniteRun]

#print axioms actual_ring_run_exact
end FA1FLine
