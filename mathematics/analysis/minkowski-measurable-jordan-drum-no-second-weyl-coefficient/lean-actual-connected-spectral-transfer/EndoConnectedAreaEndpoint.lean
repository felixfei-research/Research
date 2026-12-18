import EndoTileVolume
import EndoPhysicalConnected

open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected

variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace B]

theorem physical_dirichlet_oscillation_with_area {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ))
    (μ : Fin 3→Measure B) [FiniteBoundary : ∀ s, IsFiniteMeasure (μ s)]
    (J : Fin 3→H→L[ℝ] PlaneMass) (G : Fin 3→H→L[ℝ] PlaneGrad)
    (T : ∀ s, H→L[ℝ] Lp ℝ 2 (μ s))
    (compactness : ∀ s, RellichTrace (J s) (T s))
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ s u, ‖u‖≤L*(‖J s u‖+‖G s u‖))
    (W : Fin 3→ℕ→Set B) (hW : ∀ s, Tendsto (fun n => μ s (W s n)) atTop (𝓝 0))
    (M : ℕ→Fin 3→ℝ→ℕ)
    (hDCount : ∀ s t d, d≤roomLower s t ↔ Admissible (J s) (G s) (T s) ∅ t d)
    (hMCount : ∀ n s t d, d≤M n s t ↔ Admissible (J s) (G s) (T s) (W s n) t d)
    (hNeumann : ∀ n s t, M n s t≤(neumannModes (Real.pi/roomWidth s) Real.pi t).card)
    (mixedGraph : Submodule ℝ GradGraph)
    (closedM : IsClosed (mixedGraph : Set GradGraph))
    (globalRestriction : physicalDirCore (assembledDomain D q (printedBlockSignal q))⊆mixedGraph)
    (Nlo N Nhi : ℝ→ℕ)
    (hLo : FormCounts (completedGraph (physicalCutCore D q (printedBlockSignal q))) Nlo)
    (hN : FormCounts (completedGraph (physicalDirCore (assembledDomain D q (printedBlockSignal q)))) N)
    (hHi : FormCounts mixedGraph Nhi)
    (loSum : ∀ en≥0, (Nlo en:ℝ)=paperCount D (2*q) (paperSignal (2*q)) en+passageCounts D q false en)
    (hiSum : ∀ en≥0, (Nhi en:ℝ)=mixedRoomCounts D (2*q) M en+passageCounts D q true en)
    :
    let Ω := assembledDomain D q (printedBlockSignal q)
    let area := (volume Ω).toReal
    let C := tubeLimitConstant D
    IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ JordanImage (frontier Ω) ∧
    dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier Ω)=1 ∧
    0<C ∧ Tendsto (fun ε : ℝ => ε^(D-2)*(volume (innerTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun ε : ℝ => ε^(D-2)*(volume (fullBoundaryTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    let LA := ∫ t, pair true (t^(-2/D)) ∂volume.restrict (Ioi 0)
    let LB := ∫ t, pair false (t^(-2/D)) ∂volume.restrict (Ioi 0)
    let energyA := fun n=>spectralEnergy D (paperMid (2*q) (evenIndex n))
    let energyB := fun n=>spectralEnergy D (paperMid (2*q) (oddIndex n))
    LB<LA ∧
      Tendsto energyA atTop atTop ∧ Tendsto energyB atTop atTop ∧
      Tendsto (connectedRemainder D N area ∘ energyA) atTop (𝓝 LA) ∧
      Tendsto (connectedRemainder D N area ∘ energyB) atTop (𝓝 LB) := by
  exact physical_printed_connected_dirichlet_oscillation hd hD q hq μ J G T compactness L hL hGraph W hW M
    hDCount hMCount hNeumann mixedGraph closedM globalRestriction Nlo N Nhi hLo hN hHi loSum hiSum
    (actual_connected_area D q (printedBlockSignal q) hd hD)

#print axioms physical_dirichlet_oscillation_with_area
end EndoConnected
