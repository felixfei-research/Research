import ASEPActualPalmDegreeGalerkinResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmDegreeGalerkinStrongLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (source:GlobalCloudL2):
    Tendsto (fun m:ℕ=>(actualPalmDegreeGalerkinPair ρ hρ hρ1 p hp hpos m lam hlam source).1) atTop
      (𝓝 (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam source).1):=by
  let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam source
  let L:=actualPalmGraphResolventMap lam
  have ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure:=(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam source).1
  have he:L a=source:=(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam source).2
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=min (ε/2) (lam*ε/(2*(‖L‖+1)))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  obtain ⟨b,hb,hclose⟩:=Metric.mem_closure_iff.mp (show a∈closure (↑(actualPalmCylinderGraph ρ p):Set _) from ha) δ hδ
  obtain ⟨n,hnb,hD⟩:=actualPalmCylinderPairFiniteDegree ρ hρ hρ1 p hp hpos b hb
  refine ⟨n,fun m hm=>?_⟩
  let g:=actualPalmDegreeGalerkinPair ρ hρ hρ1 p hp hpos m lam hlam source
  have hbm:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=actualPalmDegreeGraphMono ρ p hm ((actualPalmDegreeGraph ρ p n).le_topologicalClosure hnb)
  have hbD:actualDegreeAtMost m b.1:=fun B hB=>hD B (by omega)
  have hcomp:=actualPalmGalerkinWeakComparison ρ hρ hρ1 p hp hpos m lam hlam source b hbm hbD
  change lam*‖g.1-b.1‖≤‖source-L b‖ at hcomp
  rw [←he,←map_sub] at hcomp
  rw [dist_eq_norm] at hclose
  have h1:‖b.1-a.1‖<ε/2:=by
    apply lt_of_le_of_lt (norm_fst_le (b-a))
    change ‖b-a‖<_
    rw [norm_sub_rev]
    exact hclose.trans_le (min_le_left _ _)
  have h2:‖g.1-b.1‖<ε/2:=by
    apply (mul_lt_mul_iff_right₀ hlam).mp
    apply hcomp.trans_lt
    have hL:=L.le_opNorm (a-b)
    apply hL.trans_lt
    have hcut:‖a-b‖<lam*ε/(2*(‖L‖+1)):=hclose.trans_le (min_le_right _ _)
    have hL0:0<‖L‖+1:=by positivity
    have hcut' := (lt_div_iff₀ (by positivity:0<2*(‖L‖+1))).mp hcut
    nlinarith [norm_nonneg (a-b)]
  change dist g.1 a.1<ε
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub g.1 b.1 a.1).trans_lt (by linarith)

#print axioms actualPalmDegreeGalerkinStrongLimit
end
end ASEPTwoPin
