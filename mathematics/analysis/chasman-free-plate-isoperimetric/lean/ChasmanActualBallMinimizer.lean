import ChasmanActualBallEnergyLimit

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3000000

/-- Existence of a genuine mean-zero normalized minimizer for the
actual first free-plate weak-H² Rayleigh infimum on the Euclidean ball.
It follows from the explicitly proved cell-mean compactness, coercive
form parallelogram, closed distributional graph, and exact physical form
continuity. No spectral compactness theorem, assumed eigenfunction,
boundary condition, or classical regularity enters. -/
theorem plate_actual_ball_rayleigh_minimizer {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃ U:PlateBallNormalizedTrial d,U.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=by
  let μ:=volume.restrict (actualOriginBall d)
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  let c:=min (1-σ) (1+((d:ℝ)-1)*σ)
  have hc:0<c:=lt_min (sub_pos.mpr hσ) hσ'
  have hw:0<ω:=plate_actual_ball_rayleigh_positive hd hτ hσ hσ'
  obtain ⟨T,hT⟩:=plate_ball_minimizing_sequence hd hτ.le hσ hσ'
  let M:=max 1 ((ω+1)/τ)
  have hM:0≤M:=zero_le_one.trans (le_max_left _ _)
  have hM1:1≤M:=le_max_left _ _
  have hMass(k:ℕ):(∫x in actualOriginBall d,(T k).F x^2)≤M:=(T k).mass ▸ hM1
  have hGrad(k:ℕ):(∑j,∫x in actualOriginBall d,(T k).G j x^2)≤M:=by
    have H:=plate_ball_integrated_coercive hτ.le hσ hσ' (T k).weak
    have HH:0≤c*(∑j,∑l,∫x in actualOriginBall d,(T k).H j l x^2):=
      mul_nonneg hc.le (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun l _=>integral_nonneg (fun x=>sq_nonneg _))))
    have HE: (T k).energy σ τ≤ω+1:=by
      have H1:1/((k:ℝ)+1)≤1:=(div_le_iff₀ (by positivity)).2 (by linarith [show 0≤(k:ℝ) by positivity])
      linarith only [(hT k).2,H1]
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hτ).mpr
    change _≤(T k).energy σ τ at H
    nlinarith only [H,HH,HE]
  obtain ⟨u,φ,hφ,hF⟩:=plate_actual_ball_weakH1_subsequence hd
    (fun k=>(T k).F) (fun k=>(T k).G) (fun k=>(T k).weak.1)
    (fun k j=>(T k).weak.2.1 j) (fun k j=>(T k).weak.2.2.2.1 j) hM hMass hGrad
  let S:ℕ→PlateBallNormalizedTrial d:=fun k=>T (φ k)
  have hFu:Tendsto (fun k=>(S k).weak.1.toLp (S k).F) atTop (𝓝 u):=hF
  have hE:Tendsto (fun k=>(T k).energy σ τ) atTop (𝓝 ω):=by
    have H:Tendsto (fun k:ℕ=>ω+1/((k:ℝ)+1)) atTop (𝓝 (ω+0)):=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [add_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun k=>(hT k).1) (fun k=>(hT k).2.le)
  have hSE:Tendsto (fun k=>(S k).energy σ τ) atTop (𝓝 ω):=hE.comp hφ.tendsto_atTop
  obtain ⟨hCG,hCH⟩:=plate_ball_min_sequence_jets_cauchy hd hτ hσ hσ' S hFu.cauchySeq hSE
  choose G hG using fun j=>cauchySeq_tendsto_of_complete (hCG j)
  choose H hH using fun j k=>cauchySeq_tendsto_of_complete (hCH j k)
  have hW:PlateWeakH2 (actualOriginBall d) (⇑u) (fun j=>⇑(G j)) (fun j k=>⇑(H j k)):=by
    refine ⟨Lp.memLp u,fun j=>Lp.memLp (G j),fun j k=>Lp.memLp (H j k),?_,?_⟩
    · intro j
      exact plate_ball_weak_partial_closed j (fun k=>(S k).F) (fun k=>(S k).G j)
        (fun k=>(S k).weak.1) (fun k=>(S k).weak.2.1 j) (fun k=>(S k).weak.2.2.2.1 j)
        u (G j) hFu (hG j)
    · intro j k
      exact plate_ball_weak_partial_closed k (fun n=>(S n).G j) (fun n=>(S n).H j k)
        (fun n=>(S n).weak.2.1 j) (fun n=>(S n).weak.2.2.1 j k) (fun n=>(S n).weak.2.2.2.2 j k)
        (G j) (H j k) (hG j) (hH j k)
  have hZero:(∫x in actualOriginBall d,u x)=0:=by
    letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
    have h1:MemLp (fun _:Fin d→ℝ=>(1:ℝ)) 2 μ:=memLp_const _
    have HL:=plate_L2_test_tendsto (fun k=>(S k).F) (fun k=>(S k).weak.1) u hFu _ h1
    simp only [mul_one] at HL
    have HE:Tendsto (fun k=>∫x in actualOriginBall d,(S k).F x) atTop (𝓝 (0:ℝ)):=by
      simp only [(fun k=>(S k).mean)];exact tendsto_const_nhds
    exact tendsto_nhds_unique HL HE
  have hOne:(∫x in actualOriginBall d,(u x)^2)=1:=by
    have HL:=plate_L2_mass_tendsto (fun k=>(S k).F) (fun k=>(S k).weak.1) u hFu
    have HM:Tendsto (fun k=>∫x in actualOriginBall d,(S k).F x^2) atTop (𝓝 (1:ℝ)):=by
      simp only [(fun k=>(S k).mass)];exact tendsto_const_nhds
    exact tendsto_nhds_unique HL HM
  let U:PlateBallNormalizedTrial d:=⟨⇑u,fun j=>⇑(G j),fun j k=>⇑(H j k),hW,hZero,hOne⟩
  refine ⟨U,?_⟩
  exact tendsto_nhds_unique (plate_ball_energy_tendsto σ τ S U G H (fun _=>rfl) (fun _ _=>rfl) hG hH) hSE

#print axioms plate_actual_ball_rayleigh_minimizer
end
end ChasmanFreePlate
