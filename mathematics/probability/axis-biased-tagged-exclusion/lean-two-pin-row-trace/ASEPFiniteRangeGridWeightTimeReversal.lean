import ASEPActualPalmGridWeightTimeReversal
import ASEPFiniteRangeGridWeightFirstCollapse
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem asepFiniteRangeGridWeightedTimeReversal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ)
    (f:Fin (n+1)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp n τ hτ f=
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) n
      (fun i=>-τ i.rev) (actualPalmReverseGridMonotone n τ hτ) (fun i=>f i.rev):=by
  induction n with
  | zero=>
    rw [asepFiniteRangeGridWeightedZero _ _ _ _ _ _ _ _ _ hf,asepFiniteRangeGridWeightedZero _ _ _ _ _ _ _ _ _ (fun i=>hf i.rev)]
    rfl
  | succ n ih=>
    rw [asepFiniteRangeGridWeightedFirstCollapse D hD hSym ρ hρ hρ1 p hp hpos n τ hτ f hf,
      asepFiniteRangeGridWeightedLastCollapse _ _ _ _ _ _ n _ _ _ (fun i=>hf i.rev)]
    rw [ih _ _ _ (asepFiniteRangeGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ _ hf)]
    congr 1
    · funext i
      change -τ i.rev.succ = -τ i.castSucc.rev
      rw [Fin.rev_castSucc]
    · funext i η
      unfold asepFiniteRangeGridFirstWeight
      simp only [Fin.rev_castSucc,Fin.rev_last]
      have h1:i.rev=0 ↔ i=Fin.last n:=by rw [←Fin.rev_last n]; exact Fin.rev_inj
      have h2:((Fin.last n).castSucc).rev=(1:Fin (n+2)):=by rw [Fin.rev_castSucc,Fin.rev_last];rfl
      simp only [h1,h2]
      by_cases hi:i=Fin.last n <;> simp only [hi,if_true,if_false]
      congr 2
      change τ 1-τ 0 = -τ 0- -τ 1; ring

#print axioms asepFiniteRangeGridWeightedTimeReversal
end
end ASEPTwoPin
