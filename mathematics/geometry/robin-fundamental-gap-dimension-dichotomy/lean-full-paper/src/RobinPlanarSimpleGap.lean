import RobinActualTopSign
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 2000000
theorem robin_actual_prefix_top_gap (K : CenteredRegion 2) {β : ℝ} (hβ : 0≤β)
    (P : EndoEigenPrefix (E:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) 2) :
    P.μ 1<P.μ 0 := by
  let J := robinEnergyMass K β
  have hm : (BulkMeasure K.region.carrier) univ≠0 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (K.region.open_carrier.measure_pos volume K.region.nonempty).ne'
  have hMax : ∀ x : RobinEnergySpace K β,‖J x‖^2≤P.μ 0*‖x‖^2 :=
    fun w=>P.maximal 0 w (fun j hj=>False.elim (by omega))
  have hle := endo_eigen_prefix_antitone P (by decide : (0:Fin 2)≤1)
  apply lt_of_le_of_ne hle
  intro he
  have h0 : P.v 0≠0 := P.orthonormal.ne_zero 0
  have h1 : P.v 1≠0 := P.orthonormal.ne_zero 1
  have he1 : endoGram J (P.v 1)=P.μ 0•P.v 1 := by rw [P.eigen 1,he]
  have hS0:=robin_actual_top_sign K hβ (P.pos 0) hMax (P.v 0) h0 (P.eigen 0)
  have hS1:=robin_actual_top_sign K hβ (P.pos 0) hMax (P.v 1) h1 he1
  have H := Lp_sign_inner_ne_zero (BulkMeasure K.region.carrier) hm (J (P.v 0)) (J (P.v 1)) hS0 hS1
  apply H
  have HH := endo_gram_inner J (P.v 0) (P.v 1)
  rw [he1] at HH
  change ⟪(P.v 0).val,P.μ 0 • (P.v 1).val⟫_ℝ=⟪J (P.v 0),J (P.v 1)⟫_ℝ at HH
  have ho : ⟪(P.v 0).val,(P.v 1).val⟫_ℝ=0 :=
    P.orthonormal.inner_eq_zero (by decide : (0:Fin 2)≠1)
  rw [real_inner_smul_right,ho,mul_zero] at HH
  exact HH.symm
#print axioms robin_actual_prefix_top_gap
end RobinFull
