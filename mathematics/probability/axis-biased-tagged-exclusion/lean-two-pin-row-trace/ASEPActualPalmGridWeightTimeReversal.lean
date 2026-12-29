import ASEPActualPalmGridWeightFirstCollapse
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem actualPalmReverseGridMonotone (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):
    Monotone (fun i:Fin (n+1)=>-τ i.rev):=by
  intro i j hij
  apply neg_le_neg
  apply hτ
  exact Fin.rev_le_rev.mpr hij

theorem actualPalmGridWeightedTimeReversal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ)
    (f:Fin (n+1)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    actualPalmGridWeightedIntegral ρ hρ hρ1 p hp n τ hτ f=
    actualPalmGridWeightedIntegral ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) n
      (fun i=>-τ i.rev) (actualPalmReverseGridMonotone n τ hτ) (fun i=>f i.rev):=by
  induction n with
  | zero=>
    rw [actualPalmGridWeightedZero _ _ _ _ _ _ _ _ hf,actualPalmGridWeightedZero _ _ _ _ _ _ _ _ (fun i=>hf i.rev)]
    rfl
  | succ n ih=>
    rw [actualPalmGridWeightedFirstCollapse ρ hρ hρ1 p hp hpos n τ hτ f hf,
      actualPalmGridWeightedLastCollapse _ _ _ _ _ n _ _ _ (fun i=>hf i.rev)]
    rw [ih _ _ _ (actualPalmGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ hf)]
    congr 1
    · funext i
      change -τ i.rev.succ = -τ i.castSucc.rev
      rw [Fin.rev_castSucc]
    · funext i η
      unfold actualPalmGridFirstWeight
      simp only [Fin.rev_castSucc,Fin.rev_last]
      have h1:i.rev=0 ↔ i=Fin.last n:=by rw [←Fin.rev_last n]; exact Fin.rev_inj
      have h2:((Fin.last n).castSucc).rev=(1:Fin (n+2)):=by rw [Fin.rev_castSucc,Fin.rev_last];rfl
      simp only [h1,h2]
      by_cases hi:i=Fin.last n <;> simp only [hi,if_true,if_false]
      congr 2
      change τ 1-τ 0 = -τ 0- -τ 1; ring

#print axioms actualPalmReverseGridMonotone
#print axioms actualPalmGridWeightedTimeReversal
end
end ASEPTwoPin
