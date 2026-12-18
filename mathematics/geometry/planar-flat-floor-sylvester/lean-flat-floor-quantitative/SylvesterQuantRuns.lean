import SylvesterFastCheck
import SylvesterOrderBase
import Mathlib.Tactic

open SylvesterGrid
namespace Sylvester

abbrev Run := Nat × Nat

def runCorner (k : Tile) (len : Nat) (s t : Bool) : IPoint :=
  (100*(k.val%11 : Nat) + if s then 100*(len : ℤ) else 0,
   11 + 99*(k.val/11 : Nat) + if t then 99 else 0)

def runPositive (a b : List IPoint) (k : Tile) (len : Nat) : Bool :=
  a.all fun x => b.all fun y => decide
    (0 < SylvesterGrid.orient x y (runCorner k len (decide (x.2 < y.2)) (decide (y.1 < x.1))))

theorem monotone_orient (x y q : IPoint) (l u b t : ℤ)
    (hxl : l≤q.1) (hxu : q.1≤u) (hyl : b≤q.2) (hyu : q.2≤t) :
    SylvesterGrid.orient x y
        ((if x.2<y.2 then u else l),(if y.1<x.1 then t else b)) ≤
      SylvesterGrid.orient x y q := by
  by_cases h₁ : x.2<y.2 <;> by_cases h₂ : y.1<x.1 <;>
    simp [SylvesterGrid.orient,h₁,h₂] <;>
    nlinarith [mul_nonneg (show 0≤u-q.1 by omega) (show 0≤max (y.2-x.2) 0 by simp),
      mul_nonneg (show 0≤q.1-l by omega) (show 0≤max (x.2-y.2) 0 by simp)]

-- Horizontal runs use tiles in a single row. The candidate program is not trusted.
theorem run_to_single {a b : List IPoint} {k k' : Tile} {len d : Nat}
    (hd : d<len) (hf : k'.val/11=k.val/11) (hg : k'.val%11=k.val%11+d)
    (h : runPositive a b k len=true) : positive a b (corners k')=true := by
  simp only [runPositive,positive,List.all_eq_true,decide_eq_true_eq] at h ⊢
  intro x hx y hy z hz
  have hq : ∃ s t, z=corner k' s t := by
    unfold corners at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨false,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨true,true,rfl⟩
  obtain ⟨s,t,rfl⟩ := hq
  let l : ℤ := 100*(k.val%11 : Nat)
  let u : ℤ := l+100*(len:ℤ)
  let b₀ : ℤ := 11+99*(k.val/11 : Nat)
  let t₀ : ℤ := b₀+99
  have hxl : l≤(corner k' s t).1 := by
    cases s <;> simp [corner,l,hg] <;> omega
  have hxu : (corner k' s t).1≤u := by
    cases s <;> simp [corner,u,l,hg] <;> omega
  have hyl : b₀≤(corner k' s t).2 := by
    cases t <;> simp [corner,b₀,hf]
  have hyu : (corner k' s t).2≤t₀ := by
    cases t <;> simp [corner,b₀,t₀,hf]
  have hm := monotone_orient x y (corner k' s t) l u b₀ t₀ hxl hxu hyl hyu
  have he : runCorner k len (decide (x.2<y.2)) (decide (y.1<x.1)) =
      ((if x.2<y.2 then u else l),(if y.1<x.1 then t₀ else b₀)) := by
    by_cases h₁ : x.2<y.2 <;> by_cases h₂ : y.1<x.1 <;> simp [runCorner,h₁,h₂,l,u,b₀,t₀]
  exact (h x hx y hy).trans_le (he.symm ▸ hm)

def rangePair (i k : Tile) (len : Nat) : Bool :=
  runPositive [(0,0)] (corners i) k len && runPositive [(11,0)] (corners i) k len

def certifyRun (q : Run) : Bool :=
  decide (q.1<121*14641 ∧ 0<q.2 ∧ q.1%11+q.2≤11) &&
    fastPair (decode q.1).1 (decode q.1).2.1 &&
    rangePair (decode q.1).1 (decode q.1).2.2 q.2 &&
    rangePair (decode q.1).2.1 (decode q.1).2.2 q.2 &&
    runPositive (corners (decode q.1).1) (corners (decode q.1).2.1) (decode q.1).2.2 q.2

theorem inRun_sound (n len j : ℕ) (h : certifyRun (n,len)=true) (hj : j<len) :
    validCode (n+j)=true := by
  simp only [certifyRun,rangePair,Bool.and_eq_true,decide_eq_true_eq,fastPair_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hn,hlen,hcap⟩,hab⟩,hac⟩,hbc⟩,hijk⟩
  have hbound : n+j<121*14641 := by omega
  have hdiv : (n+j)/11=n/11 := by omega
  have hdiv₁ : (n+j)/14641=n/14641 := by omega
  have hdiv₂ : (n+j)/121=n/121 := by omega
  have hi : (decode (n+j)).1=(decode n).1 := by simp [decode,hdiv₁]
  have hj' : (decode (n+j)).2.1=(decode n).2.1 := by simp [decode,hdiv₂]
  have hk0 : (decode (n+j)).2.2.val/11=(decode n).2.2.val/11 := by
    simp only [decode,Fin.val_ofNat]
    omega
  have hk1 : (decode (n+j)).2.2.val%11=(decode n).2.2.val%11+j := by
    simp only [decode,Fin.val_ofNat]
    omega
  have hpair (i : Tile) (hh : runPositive [(0,0)] (corners i) (decode n).2.2 len=true ∧
      runPositive [(11,0)] (corners i) (decode n).2.2 len=true) :
      pairDirect i (decode (n+j)).2.2=true := by
    simp only [pairDirect,Bool.and_eq_true]
    exact ⟨run_to_single hj hk0 hk1 hh.1,run_to_single hj hk0 hk1 hh.2⟩
  simp only [validCode,validDirect,Bool.and_eq_true,decide_eq_true_eq,hi,hj']
  exact ⟨hbound,⟨⟨hab,hpair _ hac⟩,hpair _ hbc⟩,run_to_single hj hk0 hk1 hijk⟩

def expandRun (q : Run) : List Nat := (List.range q.2).map (q.1+·)
def expandRuns (qs : List Run) : List Nat := qs.flatMap expandRun
def validatedRuns (qs : List Run) : Bool := qs.all certifyRun

theorem runs_sound (qs : List Run) (h : validatedRuns qs=true) : seen (expandRuns qs)=true := by
  apply List.all_eq_true.mpr
  intro n hn
  rcases List.mem_flatMap.mp hn with ⟨q,hq,hn⟩
  rcases List.mem_map.mp hn with ⟨j,hj,rfl⟩
  exact inRun_sound _ _ _ (List.all_eq_true.mp h q hq) (List.mem_range.mp hj)

#print axioms runs_sound
end Sylvester
