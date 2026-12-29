import ASEPActualPalmMarkedGraphMartingaleL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmMarkedCylinderMartingaleEnergyCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (T:NNReal)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),actualPalmCylinderGeneratorLp ρ p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))<ε):
    CauchySeq (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,HN⟩:=hC (ε^2/(2*(T:ℝ)+1)) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  have H:=actualPalmMarkedCylinderMartingaleL2Distance ρ hρ hρ1 p hp hpos _ _ _ _ (hg m) (hg n) (hReal m) (hReal n) T
  dsimp only at H
  let q:=actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),actualPalmCylinderGeneratorLp ρ p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))
  have hq:q<ε^2/(2*(T:ℝ)+1):=HN m hm n hn
  have hE:2*(T:ℝ)*q<ε^2:=by
    have hD:0<2*(T:ℝ)+1:=by positivity
    have Hq: (2*(T:ℝ)+1)*q<ε^2:=by linarith [(lt_div_iff₀ hD).mp hq]
    by_cases hb:0≤q
    · linarith
    · have hh:2*(T:ℝ)*q≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hb)
      exact hh.trans_lt (sq_pos_of_pos hε)
  rw [dist_eq_norm]
  change ‖_ - _‖<ε
  have Hsq:‖actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V m) (g m) T-
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T‖^2<ε^2:=H.trans_lt hE
  nlinarith [norm_nonneg (actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V m) (g m) T-
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T)]

theorem actualPalmMarkedCylinderMartingaleEnergyCompletion (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),actualPalmCylinderGeneratorLp ρ p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))<ε)
    (T:NNReal):
    ∃M:Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M):=
  cauchySeq_tendsto_of_complete (actualPalmMarkedCylinderMartingaleEnergyCauchy ρ hρ hρ1 p hp hpos V g hg hReal T hC)

#print axioms actualPalmMarkedCylinderMartingaleEnergyCauchy
#print axioms actualPalmMarkedCylinderMartingaleEnergyCompletion
end
end ASEPTwoPin
