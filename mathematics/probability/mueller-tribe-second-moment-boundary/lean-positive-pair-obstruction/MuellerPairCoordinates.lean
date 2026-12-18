import MuellerHeatSandwich
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MuellerPair

noncomputable def pairCoordinate (d : ℕ) : Euc (d+d) ≃ᵐ (Euc d×Euc d) :=
  (EuclideanSpace.measurableEquiv (Fin (d+d))).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (d+d) => ℝ)
       (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d+d))).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).trans
        (((EuclideanSpace.measurableEquiv (Fin d)).symm).prodCongr
          ((EuclideanSpace.measurableEquiv (Fin d)).symm))))

theorem pairCoordinate_preserving (d : ℕ) :
    MeasurePreserving (pairCoordinate d) volume (volume.prod volume) := by
  have h₁ := EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+d))
  have h₂ := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d+d) => ℝ)
      (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d+d))).symm
  have h₃ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)
  have h₄ := (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm
  have hp : MeasurePreserving
      (fun x : (Fin d→ℝ)×(Fin d→ℝ) => (WithLp.toLp 2 x.1,WithLp.toLp 2 x.2))
      (volume.prod volume) (volume.prod volume) := by
    refine ⟨(h₄.measurable.comp measurable_fst).prodMk (h₄.measurable.comp measurable_snd),?_⟩
    change Measure.map (Prod.map (EuclideanSpace.measurableEquiv (Fin d)).symm
      (EuclideanSpace.measurableEquiv (Fin d)).symm) (volume.prod volume)=volume.prod volume
    rw [←Measure.map_prod_map volume volume h₄.measurable h₄.measurable,h₄.map_eq]
  exact (hp.comp (h₃.comp (h₂.comp h₁)))

noncomputable def coordinateTrial {d : ℕ} (ε : ℝ) (g h : Euc d→ℝ) : Euc (d+d)→ℝ :=
  annularPair ε g h ∘ pairCoordinate d

theorem coordinate_trial_unit {d : ℕ} (g h : Euc d→ℝ) {ε : ℝ} (hε : 0<ε)
    (hgn : (∫ z,g z^2)=1) (hhn : (∫ r,h r^2)=1) :
    (∫ z,coordinateTrial ε g h z^2)=1 := by
  have he := (pairCoordinate_preserving d).integral_comp (pairCoordinate d).measurableEmbedding
    (fun z => annularPair ε g h z^2)
  exact he.trans (pair_sq_norm g h hε hgn hhn)

theorem actual_trial_amplitude {d : ℕ} (g h : Euc d→ℝ) {ε G B : ℝ} (hε : 0<ε)
    (hG0 : ∀ z,0≤g z) (hB0 : ∀ z,0≤h z) (hG : ∀ z,g z≤G) (hB : ∀ z,h z≤B)
    (x : Euc (d+d)) :
    0≤coordinateTrial ε g h x ∧ coordinateTrial ε g h x≤(G*B)*ε^(-(d:ℝ)/2) := by
  have hh := Real.rpow_pos_of_pos hε (-(d:ℝ)/2)
  unfold coordinateTrial annularPair normalizedDilation
  simp only [Function.comp_apply]
  refine ⟨mul_nonneg (hG0 _) (mul_nonneg hh.le (hB0 _)),?_⟩
  rw [mul_left_comm _ _ _,mul_comm (G*B)]
  apply mul_le_mul_of_nonneg_left _ hh.le
  exact mul_le_mul (hG _) (hB _) (hB0 _) ((hG0 0).trans (hG 0))

end MuellerPair
