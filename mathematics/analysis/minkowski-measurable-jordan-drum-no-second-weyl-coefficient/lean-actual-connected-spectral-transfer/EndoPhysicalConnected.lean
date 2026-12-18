import EndoDirichletGraph
open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected

variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace B]

theorem physical_printed_connected_dirichlet_oscillation {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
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
    (areaSum : (volume (assembledDomain D q (printedBlockSignal q))).toReal=paperArea D (2*q)+passageTotalArea D q) :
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
  have ⟨o,c,k,j,dim,hC,ht,ht',_,_⟩ := printed_jordan_geometry hd hD q hq (printedBlockSignal q)
  refine ⟨o,c,k,j,dim,hC,ht,ht',?_⟩
  obtain ⟨W0,bounds,ground,stable⟩ :=
    printed_room_excess_controls μ J G T compactness L hL hGraph W hW M hDCount hMCount hNeumann (2*q)
  let p := 2*q
  let LA := ∫ t, pair true (t^(-2/D)) ∂volume.restrict (Ioi 0)
  let LB := ∫ t, pair false (t^(-2/D)) ∂volume.restrict (Ioi 0)
  have hs : LB<LA := by
    apply sub_pos.mp
    change 0 < (∫ t, pair true (t^(-2/D)) ∂volume.restrict (Ioi 0)) -
      (∫ t, pair false (t^(-2/D)) ∂volume.restrict (Ioi 0))
    rw [← integral_sub (pair_profile_integrable hd hD true) (pair_profile_integrable hd hD false)]
    exact strict_pure_profiles hd
  have hp : 0<2/D := by positivity
  let EA := fun n=>spectralEnergy D (paperMid p (evenIndex n))
  let EB := fun n=>spectralEnergy D (paperMid p (oddIndex n))
  refine ⟨hs,(tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp evenIndex_inf),
    (tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp oddIndex_inf),?_,?_⟩
  · apply connected_spectral_limit hd hD q W0 M bounds ground stable _ _ mixedGraph
      closedM (actual_cut_core_extension D q (printedBlockSignal q)) globalRestriction Nlo N Nhi hLo hN hHi loSum hiSum _ areaSum evenIndex evenIndex_inf true
    intro n
    have he : (evenIndex n+1)%2=1 := by unfold evenIndex; omega
    simp [he]
  · apply connected_spectral_limit hd hD q W0 M bounds ground stable _ _ mixedGraph
      closedM (actual_cut_core_extension D q (printedBlockSignal q)) globalRestriction Nlo N Nhi hLo hN hHi loSum hiSum _ areaSum oddIndex oddIndex_inf false
    intro n
    have he : (oddIndex n+1)%2≠1 := by unfold oddIndex; omega
    simp [he]

#print axioms physical_printed_connected_dirichlet_oscillation
end EndoConnected
