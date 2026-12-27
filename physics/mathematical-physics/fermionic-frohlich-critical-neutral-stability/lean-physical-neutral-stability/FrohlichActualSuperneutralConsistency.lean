import FrohlichActualSuperneutralRayleigh
/-! The physical superneutral construction is genuinely an extension:
at U=2α its graph, not just its energy bound, is the original neutral
self-adjoint Hamiltonian graph. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace LinearPMap
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]{q:ℕ}{α:ℝ}{hα:0≤α}

theorem actual_superneutral_shifted_neutral_eq (x:ActualFreeFockGraph ι q):
    actualSuperneutralShiftedQ (2*α) α hα x=actualShiftedFockQ α hα x:=by
  unfold actualSuperneutralShiftedQ
  ring

theorem actual_superneutral_inner_neutral_eq (x y:ActualFreeFockGraph ι q):
    actualSuperneutralEnergyInner (2*α) α hα x y=actualEnergyInner α hα x y:=by
  unfold actualSuperneutralEnergyInner actualEnergyInner
  have H:actualSuperneutralShiftedQ (ι:=ι) (q:=q) (2*α) α hα=actualShiftedFockQ α hα:=
    funext actual_superneutral_shifted_neutral_eq
  rw [H]

theorem actual_superneutral_neutral_graph_eq:
    (actualSuperneutralFrohlichHamiltonian ι q (2*α) α hα le_rfl).graph=
      (actualNeutralFrohlichHamiltonian ι q α hα).graph:=by
  ext p
  rcases p with ⟨x,z⟩
  rw [actual_superneutral_Frohlich_operator_graph (U:=2*α) (hα:=hα) (hU:=le_rfl) x z,actual_neutral_Frohlich_operator_graph (α:=α) (hα:=hα) x z]
  constructor
  · rintro ⟨u,hu,H⟩
    let v:ActualFockEnergy ι q α hα:=ActualFockEnergy.mk u.free
    refine ⟨v,hu,?_⟩
    intro w
    let w':ActualSuperneutralEnergy ι q (2*α) α hα le_rfl:=ActualSuperneutralEnergy.mk w.free
    have HH:=H w'
    rw [actual_superneutral_inner_neutral_eq] at HH
    exact HH
  · rintro ⟨u,hu,H⟩
    let v:ActualSuperneutralEnergy ι q (2*α) α hα le_rfl:=ActualSuperneutralEnergy.mk u.free
    refine ⟨v,hu,?_⟩
    intro w
    let w':ActualFockEnergy ι q α hα:=ActualFockEnergy.mk w.free
    rw [actual_superneutral_inner_neutral_eq]
    exact H w'

theorem actual_superneutral_spectral_inf_lower (U:ℝ)(hU:2*α≤U)(hq:0<q)(hαp:0<α):
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2)*(Fintype.card ι:ℝ))≤
      sInf (londonRealSpectrum (actualSuperneutralFrohlichHamiltonian ι q U α hα hU)):=by
  let S:=londonRealSpectrum (actualSuperneutralFrohlichHamiltonian ι q U α hα hU)
  let E:=sInf (actualSuperneutralCompactRayleighValues ι q U α hα hU)
  have H:IsGLB S E:=actual_superneutral_core_spectral_bottom (U:=U) (hα:=hα) (hU:=hU) hq
  have hNE:S.Nonempty:=by
    by_contra h
    have h0:S=∅:=Set.not_nonempty_iff_eq_empty.mp h
    have h1:=H.2 (show E+1∈lowerBounds S by simp [h0])
    linarith
  have hB:BddBelow S:=⟨E,H.1⟩
  exact (isGLB_csInf hNE hB).2 (actual_superneutral_real_spectrum_lower (U:=U) (hα:=hα) (hU:=hU) hq hαp)
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_neutral_graph_eq
#print axioms NeutralFrohlichFock.actual_superneutral_spectral_inf_lower
