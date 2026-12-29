import ASEPFiniteRangeCycleProductSplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeInsideCycleObservable {ι:Type*} [Fintype ι] (v:ι↪Site) (L:Site→Fin 3)
    (f:(Site→Bool)→ℂ) (a:ASEPFiniteRangeCycleState ι):ℂ:=
  if h:(asepFiniteRangeCycleTagIndices a).card=1 then
    f (asepFiniteRangeAbsoluteTagDecode (v (asepFiniteRangeCycleTagIndex a h)) (asepFiniteRangeCycleFill v a L)) else 0

def asepFiniteRangeOutsideCycleObservable {ι:Type*} (v:ι↪Site) (L:Site→Fin 3) (b:Site)
    (f:(Site→Bool)→ℂ) (a:ASEPFiniteRangeCycleState ι):ℂ:=
  f (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v a L))

theorem asepFiniteRangeInsideCycleObservableMask {ι:Type*} [Fintype ι] (v:ι↪Site) (L:Site→Fin 3)
    (f:(Site→Bool)→ℂ) (t:ι) (m:({j:ι//j≠t})→Bool):
    asepFiniteRangeInsideCycleObservable v L f (asepFiniteRangeCycleInsideMask t m)=
      f (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) L)):=by
  unfold asepFiniteRangeInsideCycleObservable
  rw [dif_pos (asepFiniteRangeCycleInsideMaskCard t m),asepFiniteRangeCycleInsideMaskIndex]

theorem asepFiniteRangeInsideCycleObservableUpdate {ι:Type*} [Fintype ι] [DecidableEq ι] (v:ι↪Site)
    (L:Site→Fin 3) (f:(Site→Bool)→ℂ)
    (a:ASEPFiniteRangeCycleState ι) (e:ι≃ι) (i:ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1) (hL:∀x,L x≠2) (hAct:asepFiniteRangeCycleActive e i a):
    let t:=asepFiniteRangeCycleTagIndex a ha
    let η:=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)
    asepFiniteRangeInsideCycleObservable v L f (asepFiniteRangeCycleSwap e i a)=
      if t=i then f (η∘asepFiniteRangePalmEquiv (v (e i)-v i))
      else f (η∘Equiv.swap (squeezeSite (v i-v t)) (squeezeSite (v (e i)-v t))):=by
  let t:=asepFiniteRangeCycleTagIndex a ha
  let η:=asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v a L)
  have hb:(asepFiniteRangeCycleTagIndices (asepFiniteRangeCycleSwap e i a)).card=1:=by
    unfold asepFiniteRangeCycleTagIndices at *
    rw [asepFiniteRangeCycleTagCardSwap,ha]
  have H:=asepFiniteRangeCycleFillInsideTagUpdate v a L e i ha hb hL hAct
  change (if t=i then _ else _) at H
  unfold asepFiniteRangeInsideCycleObservable
  rw [dif_pos hb]
  change _=(if t=i then _ else _)
  by_cases h:t=i
  · rw [if_pos h] at H ⊢
    exact congrArg f H.2
  · rw [if_neg h] at H ⊢
    exact congrArg f H.2

theorem asepFiniteRangePhysicalCycleBlockSector {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(v:ι↪Site) (L:Site→Fin 3) (b:Site) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
      (f g:(Site→Bool)→ℂ),
    (let q:=fun a b=>asepFiniteRangeCyclePalmWeight ρ 1 a*asepFiniteRangeCycleKernel e a b
     let F:=asepFiniteRangeInsideCycleObservable v L f
     let G:=asepFiniteRangeInsideCycleObservable v L g
     ‖asepFiniteRangeFiniteComplexPair q F G‖≤C*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q F)*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q G))∧
    (let q:=fun a b=>asepFiniteRangeCyclePalmWeight ρ 0 a*asepFiniteRangeCycleKernel e a b
     let F:=asepFiniteRangeOutsideCycleObservable v L b f
     let G:=asepFiniteRangeOutsideCycleObservable v L b g
     ‖asepFiniteRangeFiniteComplexPair q F G‖≤C*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q F)*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q G)):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeCyclePalmComplexSector e
  exact ⟨C,hC,fun v L b ρ hρ hρ1 f g=>⟨H ρ hρ hρ1 1 _ _,H ρ hρ hρ1 0 _ _⟩⟩

#print axioms asepFiniteRangeInsideCycleObservableMask
#print axioms asepFiniteRangeInsideCycleObservableUpdate
#print axioms asepFiniteRangePhysicalCycleBlockSector
end
end ASEPTwoPin
