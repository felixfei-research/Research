import ASEPActualGenericBoolCylinder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmFiniteChainRestrict (n m:ℕ) (h:n≤m) (a:Fin (m+1)→ActualPalmConfig):Fin (n+1)→ActualPalmConfig:=
  fun i=>a (Fin.castLE (Nat.succ_le_succ h) i)

theorem actualPalmFiniteChainRestrictMeasurable (n m:ℕ) (h:n≤m):
    Measurable (actualPalmFiniteChainRestrict n m h):=
  measurable_pi_lambda _ fun i=>measurable_pi_apply _

theorem actualPalmFiniteChainRestrictConsistent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n m:ℕ) (h:n≤m):
    Measure.map (actualPalmFiniteChainRestrict n m h) (actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt m)=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n:=by
  induction m,h using Nat.le_induction with
  | base=>
    have he:actualPalmFiniteChainRestrict n n (le_refl n)=id:=by funext a i;unfold actualPalmFiniteChainRestrict;rw [Fin.castLE_refl];rfl
    rw [he,Measure.map_id]
  | succ m hm ih=>
    have he:actualPalmFiniteChainRestrict n (m+1) (hm.trans (Nat.le_succ m))=actualPalmFiniteChainRestrict n m hm∘(fun a:Fin (m+2)→ActualPalmConfig=>Fin.init a):=by
      funext a i
      change a (Fin.castLE (Nat.succ_le_succ (hm.trans (Nat.le_succ m))) i)=a ((Fin.castLE (Nat.succ_le_succ hm) i).castSucc)
      rw [Fin.castSucc_castLE]
    rw [he,←Measure.map_map (actualPalmFiniteChainRestrictMeasurable n m hm) (measurable_pi_lambda _ fun i=>measurable_pi_apply i.castSucc),actualPalmFiniteChainPrefix,ih]

abbrev ActualPalmChainPath:=(ℕ×Site)→Bool

def actualPalmChainPathFill (n:ℕ) (a:Fin (n+1)→ActualPalmConfig):ActualPalmChainPath:=
  fun k=>if h:k.1≤n then a ⟨k.1,by omega⟩ k.2 else false

theorem actualPalmChainPathFillMeasurable (n:ℕ):Measurable (actualPalmChainPathFill n):=by
  apply measurable_pi_lambda
  intro k
  by_cases h:k.1≤n
  · simp [actualPalmChainPathFill,h]
    exact (measurable_pi_apply k.2).comp (measurable_pi_apply (⟨k.1,by omega⟩:Fin (n+1)))
  · simp [actualPalmChainPathFill,h]

def actualPalmChainPathRestrict (n:ℕ) (a:ActualPalmChainPath):Fin (n+1)→ActualPalmConfig:=fun i x=>a (i.1,x)

theorem actualPalmChainPathRestrictMeasurable (n:ℕ):Measurable (actualPalmChainPathRestrict n):=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply (i.1,x)

theorem actualPalmChainPathRestrictFill (n:ℕ) (a:Fin (n+1)→ActualPalmConfig):actualPalmChainPathRestrict n (actualPalmChainPathFill n a)=a:=by
  funext i x
  have h:i.1≤n:=by omega
  simp [actualPalmChainPathRestrict,actualPalmChainPathFill,h]

def ActualPalmChainTimeSupport (n:ℕ) (s:Set ActualPalmChainPath):Prop:=
  ∀a b:ActualPalmChainPath,(∀k:ℕ×Site,k.1≤n→a k=b k)→(a∈s↔b∈s)

theorem actualPalmChainTimeSupportExists (s:Set ActualPalmChainPath) (hs:ActualBoolCylinderSet s):
    ∃n,ActualPalmChainTimeSupport n s:=by
  obtain ⟨V,hV⟩:=hs
  refine ⟨V.sup Prod.fst,fun a b h=>hV a b (fun k hk=>h k (Finset.le_sup hk))⟩

theorem actualPalmChainTimeSupportMono (n m:ℕ) (hnm:n≤m) (s:Set ActualPalmChainPath) (hs:ActualPalmChainTimeSupport n s):
    ActualPalmChainTimeSupport m s:=fun a b h=>hs a b (fun k hk=>h k (hk.trans hnm))

theorem actualPalmChainFillSetConsistent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n m:ℕ) (h:n≤m) (s:Set ActualPalmChainPath) (hs:MeasurableSet s) (hns:ActualPalmChainTimeSupport n s):
    actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n (actualPalmChainPathFill n ⁻¹' s)=
    actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt m (actualPalmChainPathFill m ⁻¹' s):=by
  rw [←actualPalmFiniteChainRestrictConsistent ρ hρ hρ1 p hp dt hdt n m h,Measure.map_apply (actualPalmFiniteChainRestrictMeasurable n m h) (hs.preimage (actualPalmChainPathFillMeasurable n))]
  congr 1
  ext a
  change actualPalmChainPathFill n (actualPalmFiniteChainRestrict n m h a)∈s ↔ actualPalmChainPathFill m a∈s
  apply hns
  intro k hk
  simp [actualPalmChainPathFill,hk,hk.trans h,actualPalmFiniteChainRestrict]

#print axioms actualPalmFiniteChainRestrictConsistent
#print axioms actualPalmChainPathFillMeasurable
#print axioms actualPalmChainPathRestrictFill
#print axioms actualPalmChainTimeSupportExists
#print axioms actualPalmChainFillSetConsistent
end
end ASEPTwoPin
