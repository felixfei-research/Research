import ASEPActualPalmTaggedCorrectorGridGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmTaggedCorrectorGridCylinderApprox (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (δ:ℝ) (hδ:0<δ):
    ∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),∀ᶠn:ℕ in atTop,
      let q:=actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n
      let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
      32*actualPalmGraphEnergy (q-r)+4*‖q.2-r.2‖^2≤δ:=by
  let Q:=fun n=>actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n
  let hQ:=fun n=>actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n
  let U:=fun n=>actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k
  let u:=actualPalmCorrectorArrowGradientLimit ρ hρ hρ1 p hp hpos k hv
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv-actualPalmTaggedDriftCloud ρ p k
  have hU:Tendsto U atTop (𝓝 u):=(actualPalmCorrectorArrowGradientStrongLimit ρ hρ hρ1 p hp hpos k hv).comp actualPalmCorrectorGridMassLimit
  have hL:Tendsto (fun n=>(Q n).2) atTop (𝓝 b):=actualPalmTaggedCorrectorGridGeneratorStrong ρ hρ hρ1 p hp hpos k hv
  let d:=Real.sqrt (δ/1000)
  have hd:0<d:=Real.sqrt_pos.mpr (by positivity)
  have hd2:d^2=δ/1000:=Real.sq_sqrt (by positivity)
  have hUt:Tendsto (fun n=>‖U n-u‖) atTop (𝓝 0):=by simpa using (hU.sub (tendsto_const_nhds (x:=u))).norm
  have hLt:Tendsto (fun n=>‖(Q n).2-b‖) atTop (𝓝 0):=by simpa using (hL.sub (tendsto_const_nhds (x:=b))).norm
  obtain ⟨N,HN⟩:=eventually_atTop.mp ((hUt.eventually (Iio_mem_nhds hd)).and (hLt.eventually (Iio_mem_nhds hd)))
  have hN1:‖U N-u‖<d∧‖(Q N).2-b‖<d:=HN N le_rfl
  have hcl:Q N∈closure (actualPalmCylinderGraph ρ p:Set _):=hQ N
  obtain ⟨r,hr,hR⟩:=Metric.mem_closure_iff.mp hcl (d/2) (by positivity)
  obtain ⟨V,g,hg,he⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos r hr
  have hr':r∈(actualPalmCylinderGraph ρ p).topologicalClosure:=(actualPalmCylinderGraph ρ p).le_topologicalClosure hr
  let R:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos r hr'
  have hD:‖Q N-r‖<d/2:=by simpa [dist_eq_norm] using hR
  have hE:‖U N-R‖<d:=by
    unfold U R actualPalmCorrectorArrowGradient
    rw [←actualPalmArrowGradientGraphSub,←sq_lt_sq₀ (norm_nonneg _) hd.le,actualPalmArrowGradientClosedGraphExact]
    have hE:=actualPalmGraphEnergyNormUpper (Q N-r)
    have hsq:‖Q N-r‖^2<(d/2)^2:=(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hD
    change 2*actualPalmGraphEnergy (Q N-r)<d^2
    nlinarith
  have hLr:‖(Q N).2-r.2‖<d:=by
    have h:=norm_snd_le (Q N-r)
    change ‖(Q N).2-r.2‖≤‖Q N-r‖ at h
    exact (h.trans_lt hD).trans (by linarith)
  refine ⟨V,g,hg,?_⟩
  filter_upwards [eventually_atTop.mpr ⟨N,HN⟩] with n hn
  dsimp only
  rw [←he]
  have h1:‖U n-R‖≤3*d:=by
    have H1:=dist_triangle (U n) u (U N)
    have H2:=dist_triangle (U n) (U N) R
    simp only [dist_eq_norm] at H1 H2
    rw [norm_sub_rev u (U N)] at H1
    linarith [hn.1,hN1.1,hE]
  have h2:‖(Q n).2-r.2‖≤3*d:=by
    have H1:=dist_triangle (Q n).2 b (Q N).2
    have H2:=dist_triangle (Q n).2 (Q N).2 r.2
    simp only [dist_eq_norm] at H1 H2
    rw [norm_sub_rev b (Q N).2] at H1
    linarith [hn.2,hN1.2,hLr]
  have hE1:‖U n-R‖^2=2*actualPalmGraphEnergy (Q n-r):=by
    unfold U R actualPalmCorrectorArrowGradient
    rw [←actualPalmArrowGradientGraphSub,actualPalmArrowGradientClosedGraphExact]
    rfl
  have hS1:‖U n-R‖^2≤(3*d)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
  have hS2:‖(Q n).2-r.2‖^2≤(3*d)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
  rw [←show r.2=actualPalmCylinderGeneratorLp ρ p V g hg from congrArg Prod.snd he]
  change 32*actualPalmGraphEnergy (Q n-r)+4*‖(Q n).2-r.2‖^2≤δ
  nlinarith [hE1,hd2]

#print axioms actualPalmTaggedCorrectorGridCylinderApprox
end
end ASEPTwoPin
