import EndoActualEigenCount
import EndoActualSpectralLimit
import EndoJordanGeometry
open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoActualSpectralCount (D : ℝ) (q : ℕ) (E : ℝ) : ℕ :=
  Module.finrank ℝ (endoActualLowEigenspace D q E)

theorem endo_actual_spectral_count_eq {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) :
    endoActualSpectralCount D q=endoActualCount hd hD q :=
  funext (endo_actual_eigen_count hd hD q hq)

theorem endo_original_printed_jordan_drum {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) :
    let Ω := endoActualDomain D q
    let area := (volume Ω).toReal
    let C := tubeLimitConstant D
    IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ JordanImage (frontier Ω) ∧
    dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier Ω)=1 ∧
    0<C ∧ Tendsto (fun ε : ℝ => ε^(D-2)*(volume (innerTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun ε : ℝ => ε^(D-2)*(volume (fullBoundaryTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    tubeExponent (fun ε => (volume (innerTube Ω ε)).toReal)=D ∧
    tubeExponent (fun ε => (volume (fullBoundaryTube Ω ε)).toReal)=D ∧
    let LA := ∫ t, pair true (t^(-2/D)) ∂volume.restrict (Ioi 0)
    let LB := ∫ t, pair false (t^(-2/D)) ∂volume.restrict (Ioi 0)
    let energyA := fun n=>spectralEnergy D (paperMid (2*q) (evenIndex n))
    let energyB := fun n=>spectralEnergy D (paperMid (2*q) (oddIndex n))
    LB<LA ∧
      Tendsto energyA atTop atTop ∧ Tendsto energyB atTop atTop ∧
      Tendsto (connectedRemainder D (endoActualSpectralCount D q) area ∘ energyA) atTop (𝓝 LA) ∧
      Tendsto (connectedRemainder D (endoActualSpectralCount D q) area ∘ energyB) atTop (𝓝 LB) := by
  have ⟨o,c,k,j,dim,hC,ht,ht',hI,hB⟩ := printed_jordan_geometry hd hD q hq (printedBlockSignal q)
  refine ⟨o,c,k,j,dim,hC,ht,ht',hI,hB,?_⟩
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
  have hArea := actual_connected_area D q (printedBlockSignal q) hd hD
  refine ⟨hs,(tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp evenIndex_inf),
    (tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp oddIndex_inf),?_,?_⟩
  · rw [endo_actual_spectral_count_eq hd hD q hq]
    apply endo_actual_spectral_limit hd hD q hq _ hArea evenIndex evenIndex_inf true
    intro n
    have he : (evenIndex n+1)%2=1 := by unfold evenIndex; omega
    simp [he]
  · rw [endo_actual_spectral_count_eq hd hD q hq]
    apply endo_actual_spectral_limit hd hD q hq _ hArea oddIndex oddIndex_inf false
    intro n
    have he : (oddIndex n+1)%2≠1 := by unfold oddIndex; omega
    simp [he]

theorem original_jordan_drum_full {D : ℝ} (hd : 1<D) (hD : D<2) :
    ∃ q : ℕ, (D-1)/(2-D)<(q:ℝ) ∧
    let Ω := endoActualDomain D q
    let area := (volume Ω).toReal
    let C := tubeLimitConstant D
    IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ JordanImage (frontier Ω) ∧
    dimH ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' frontier Ω)=1 ∧
    0<C ∧ Tendsto (fun ε : ℝ => ε^(D-2)*(volume (innerTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun ε : ℝ => ε^(D-2)*(volume (fullBoundaryTube Ω ε)).toReal) (𝓝[>] 0) (𝓝 C) ∧
    tubeExponent (fun ε => (volume (innerTube Ω ε)).toReal)=D ∧
    tubeExponent (fun ε => (volume (fullBoundaryTube Ω ε)).toReal)=D ∧
    ∃ LA LB : ℝ, LB<LA ∧ ∃ EA EB : ℕ→ℝ,
      Tendsto EA atTop atTop ∧ Tendsto EB atTop atTop ∧
      Tendsto (connectedRemainder D (endoActualSpectralCount D q) area ∘ EA) atTop (𝓝 LA) ∧
      Tendsto (connectedRemainder D (endoActualSpectralCount D q) area ∘ EB) atTop (𝓝 LB) := by
  obtain ⟨q,hq⟩:=exists_nat_gt ((D-1)/(2-D))
  obtain ⟨o,c,k,j,dim,hC,ht,ht',hI,hB,H⟩:=endo_original_printed_jordan_drum hd hD q hq
  refine ⟨q,hq,o,c,k,j,dim,hC,ht,ht',hI,hB,_,_,H.1,_,_,H.2⟩

#print axioms endo_actual_spectral_count_eq
#print axioms endo_original_printed_jordan_drum
#print axioms original_jordan_drum_full
end EndoConnected
