import ASEPFiniteRangeActualMatchedResidualStrong
import ASEPFiniteRangeCloudGraphEndpointUnitMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeGraphStrongCylinderApprox (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (Q:ℕ→GlobalCloudL2×GlobalCloudL2) (hQ:∀n,Q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (u:ASEPFiniteRangeArrowL2 D) (b:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (Q n) (hQ n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(Q n).2) atTop (𝓝 b))
    (δ:ℝ) (hδ:0<δ):
    ∃(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),∀ᶠn:ℕ in atTop,
      let q:=Q n
      let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
      32*actualPalmGraphEnergy (q-r)+4*‖q.2-r.2‖^2≤δ:=by
  let U:=fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (Q n) (hQ n)
  let d:=Real.sqrt (δ/1000)
  have hd:0<d:=Real.sqrt_pos.mpr (by positivity)
  have hd2:d^2=δ/1000:=Real.sq_sqrt (by positivity)
  have hUt:Tendsto (fun n=>‖U n-u‖) atTop (𝓝 0):=by simpa using (hU.sub (tendsto_const_nhds (x:=u))).norm
  have hLt:Tendsto (fun n=>‖(Q n).2-b‖) atTop (𝓝 0):=by simpa using (hL.sub (tendsto_const_nhds (x:=b))).norm
  obtain ⟨N,HN⟩:=eventually_atTop.mp ((hUt.eventually (Iio_mem_nhds hd)).and (hLt.eventually (Iio_mem_nhds hd)))
  have hN1:‖U N-u‖<d∧‖(Q N).2-b‖<d:=HN N le_rfl
  have hcl:Q N∈closure (asepFiniteRangeCylinderGraph ρ D p:Set _):=hQ N
  obtain ⟨r,hr,hR⟩:=Metric.mem_closure_iff.mp hcl (d/2) (by positivity)
  obtain ⟨V,g,hg,he⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos r hr
  have hr':r∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=(asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure hr
  let R:=asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos r hr'
  have hdist:‖Q N-r‖<d/2:=by simpa [dist_eq_norm] using hR
  have hE:‖U N-R‖<d:=by
    unfold U R
    rw [←asepFiniteRangeArrowGradientGraphSub,←sq_lt_sq₀ (norm_nonneg _) hd.le,asepFiniteRangeArrowGradientClosedGraphExact]
    have hE:=actualPalmGraphEnergyNormUpper (Q N-r)
    have hsq:‖Q N-r‖^2<(d/2)^2:=(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hdist
    change 2*actualPalmGraphEnergy (Q N-r)<d^2
    nlinarith
  have hLr:‖(Q N).2-r.2‖<d:=by
    have h:=norm_snd_le (Q N-r)
    change ‖(Q N).2-r.2‖≤‖Q N-r‖ at h
    exact (h.trans_lt hdist).trans (by linarith)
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
    unfold U R
    rw [←asepFiniteRangeArrowGradientGraphSub,asepFiniteRangeArrowGradientClosedGraphExact]
  have hS1:‖U n-R‖^2≤(3*d)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
  have hS2:‖(Q n).2-r.2‖^2≤(3*d)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
  rw [←show r.2=asepFiniteRangeCylinderGeneratorLp ρ D p V g hg from congrArg Prod.snd he]
  change 32*actualPalmGraphEnergy (Q n-r)+4*‖(Q n).2-r.2‖^2≤δ
  nlinarith [hE1,hd2]

#print axioms asepFiniteRangeGraphStrongCylinderApprox
end
end ASEPTwoPin
