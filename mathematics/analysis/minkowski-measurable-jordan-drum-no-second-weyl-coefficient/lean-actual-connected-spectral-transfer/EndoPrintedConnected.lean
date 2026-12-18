import EndoConnectedSpectrum
import EndoJordanGeometry

open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected

def printedBlockSignal (q b : ℕ) : Bool := paperSignal (2*q) (blockEdge (2*q) b)

theorem printedBlock_signal_matches {q b j : ℕ}
    (hb : blockEdge (2*q) b≤j) (hj : j<blockEdge (2*q) (b+1)) :
    paperSignal (2*q) j=printedBlockSignal q b := by
  have hB (k : ℕ) (hk₁ : blockEdge (2*q) b≤k) (hk₂ : k<blockEdge (2*q) (b+1)) :
      blockIndex (2*q) k=b+1 := by
    let U := blockExists (2*q) k
    change Nat.find U=b+1
    refine le_antisymm (Nat.find_min' U (by omega)) ?_
    by_contra! hc
    have he := (Nat.find_spec U).trans (blockEdge_mono (2*q) (show Nat.find U≤b by omega))
    omega
  have hin : blockEdge (2*q) b<blockEdge (2*q) (b+1) := by rw [blockEdge_succ]; exact Nat.lt_add_of_pos_right (by positivity)
  have hAll : blockIndex (2*q) j=blockIndex (2*q) (blockEdge (2*q) b) := by
    rw [hB _ hb hj,hB _ le_rfl hin]
  have hTop : blockTop (2*q) j=blockTop (2*q) (blockEdge (2*q) b) := by unfold blockTop; rw [hAll]
  rw [printedBlockSignal,paperSignal,paperSignal]
  congr 1
  simp only [paperEpoch]
  have hEx : (fun n=>j+1≤paperEdge (2*q) n) =
      (fun n=>blockEdge (2*q) b+1≤paperEdge (2*q) n) := by
    funext n
    apply propext
    by_cases hb' : epochBase n≤b
    · have he : paperEdge (2*q) n≤blockEdge (2*q) b := blockEdge_mono _ hb'
      omega
    · have he : blockEdge (2*q) (b+1)≤paperEdge (2*q) n := blockEdge_mono _ (by omega)
      omega
  -- The minima use extensionally identical predicates on epoch indices.
  rw [Nat.find_congr' (fun {n} => iff_of_eq (congrFun hEx n))]

variable {H E K B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [MeasurableSpace B]

/-- Spectral transfer on the printed connected geometry. The weak-gradient
coordinate identification, smooth-core extension/restriction, direct-sum
spectral counts and the area additivity remain explicit inputs. -/
theorem printed_connected_dirichlet_oscillation {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ))
    (μ : Fin 3→Measure B) [FiniteBoundary : ∀ s, IsFiniteMeasure (μ s)]
    (J : Fin 3→H→L[ℝ] E) (G : Fin 3→H→L[ℝ] K)
    (T : ∀ s, H→L[ℝ] Lp ℝ 2 (μ s))
    (compactness : ∀ s, RellichTrace (J s) (T s))
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ s u, ‖u‖≤L*(‖J s u‖+‖G s u‖))
    (W : Fin 3→ℕ→Set B) (hW : ∀ s, Tendsto (fun n => μ s (W s n)) atTop (𝓝 0))
    (M : ℕ→Fin 3→ℝ→ℕ)
    (hDCount : ∀ s t d, d≤roomLower s t ↔ Admissible (J s) (G s) (T s) ∅ t d)
    (hMCount : ∀ n s t d, d≤M n s t ↔ Admissible (J s) (G s) (T s) (W s n) t d)
    (hNeumann : ∀ n s t, M n s t≤(neumannModes (Real.pi/roomWidth s) Real.pi t).card)
    (cutDirCore globalCore : Set (E×K)) (mixedGraph : Submodule ℝ (E×K))
    (closedM : IsClosed (mixedGraph : Set (E×K)))
    (cutExtension : cutDirCore⊆globalCore) (globalRestriction : globalCore⊆mixedGraph)
    (Nlo N Nhi : ℝ→ℕ)
    (hLo : FormCounts (completedGraph cutDirCore) Nlo)
    (hN : FormCounts (completedGraph globalCore) N)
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
    ∃ (energyA energyB : ℕ→ℝ) (LA LB : ℝ), LB<LA ∧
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
  refine ⟨EA,EB,LA,LB,hs,(tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp evenIndex_inf),
    (tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp oddIndex_inf),?_,?_⟩
  · apply connected_spectral_limit hd hD q W0 M bounds ground stable cutDirCore globalCore mixedGraph
      closedM cutExtension globalRestriction Nlo N Nhi hLo hN hHi loSum hiSum _ areaSum evenIndex evenIndex_inf true
    intro n
    have he : (evenIndex n+1)%2=1 := by unfold evenIndex; omega
    simp [he]
  · apply connected_spectral_limit hd hD q W0 M bounds ground stable cutDirCore globalCore mixedGraph
      closedM cutExtension globalRestriction Nlo N Nhi hLo hN hHi loSum hiSum _ areaSum oddIndex oddIndex_inf false
    intro n
    have he : (oddIndex n+1)%2≠1 := by unfold oddIndex; omega
    simp [he]

#print axioms printed_connected_dirichlet_oscillation
end EndoConnected
