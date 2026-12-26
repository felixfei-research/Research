import LondonActualPairTensorCoreBilinear
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_energy_graph_tendsto_lift (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (z:ℕ→LondonOddH μ hDim b)(w:LondonOddH μ hDim b)
    (h:Tendsto (fun n=>londonEnergyPhysicalGraph (z n)) atTop (𝓝 (londonEnergyPhysicalGraph w))):
    Tendsto z atTop (𝓝 w):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H:Tendsto (fun n=>‖londonEnergyPhysicalGraph (z n)-londonEnergyPhysicalGraph w‖) atTop (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.mp h
  apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using H.const_mul 2)
  intro n
  rw [←map_sub]
  exact london_energy_graph_inverse_bound (z n-w)

lemma london_atomic_unperturbed_bilinear_tendsto {u v:ℕ→LondonAtomicH1Graph μ}{a b:LondonAtomicH1Graph μ}
    (hu:Tendsto u atTop (𝓝 a))(hv:Tendsto v atTop (𝓝 b)):
    Tendsto (fun n=>londonAtomicUnperturbedBilinear μ (u n) (v n)) atTop
      (𝓝 (londonAtomicUnperturbedBilinear μ a b)):=by
  exact (((londonAtomicCovCLM μ).continuous.continuousAt.tendsto.comp hu).inner
    ((londonAtomicCovCLM μ).continuous.continuousAt.tendsto.comp hv)).const_mul (1/2:ℝ)

/-- Closed-form bilinear identity on actual separated odd local H¹
products. The energy pairing is exactly the sum of the two physical
atomic form pairings times the spectator overlaps, with no unknown
spectral readout. -/
theorem actual_london_closed_odd_pair_tensor_bilinear (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (L R:ℝ)(hL:0<L)(hR:0<R)
    (u v w y:LondonAtomicH1Graph μ)
    (hu:u∈londonAtomicDirichlet μ L)(hv:v∈londonAtomicDirichlet μ R)
    (hw:w∈londonAtomicDirichlet μ L)(hy:y∈londonAtomicDirichlet μ R)
    (hOu:londonAtomicReflection μ u= -u)(hOv:londonAtomicReflection μ v= -v)
    (hOw:londonAtomicReflection μ w= -w)(hOy:londonAtomicReflection μ y= -y)
    (P Q:LondonOddH μ hDim b)
    (hP:londonEnergyPhysicalGraph P=londonPairTensorGraph μ b u v)
    (hQ:londonEnergyPhysicalGraph Q=londonPairTensorGraph μ b w y):
    ⟪P,Q⟫_ℝ=londonAtomicUnperturbedBilinear μ u w*⟪v.1,y.1⟫_ℝ+
      ⟪u.1,w.1⟫_ℝ*londonAtomicUnperturbedBilinear μ v y:=by
  obtain ⟨f,hf,hF,r,hr,hOf,hSf,hfLim⟩:=actual_london_odd_atomic_core_density μ L hL u hu hOu
  obtain ⟨g,hg,hG,s,hs,hOg,hSg,hgLim⟩:=actual_london_odd_atomic_core_density μ R hR v hv hOv
  obtain ⟨k,hk,hK,t,ht,hOk,hSk,hkLim⟩:=actual_london_odd_atomic_core_density μ L hL w hw hOw
  obtain ⟨l,hl,hJ,d,hd,hOl,hSl,hlLim⟩:=actual_london_odd_atomic_core_density μ R hR y hy hOy
  let Pn:=fun n:ℕ=>londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)
    (londonCompactAtomicTensor (f n) (g n) (hf n) (hg n) (r n) (s n) (hr n).1 (hSf n) (hSg n) (hOf n) (hOg n))
  let Qn:=fun n:ℕ=>londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)
    (londonCompactAtomicTensor (k n) (l n) (hk n) (hl n) (t n) (d n) (ht n).1 (hSk n) (hSl n) (hOk n) (hOl n))
  let F:=fun n=>londonAtomicLiteralGraph μ (f n) (hf n) (hF n)
  let G:=fun n=>londonAtomicLiteralGraph μ (g n) (hg n) (hG n)
  let U:=fun n=>londonAtomicLiteralGraph μ (k n) (hk n) (hK n)
  let V:=fun n=>londonAtomicLiteralGraph μ (l n) (hl n) (hJ n)
  have hPn(n:ℕ):londonEnergyPhysicalGraph (Pn n)=londonPairTensorGraph μ b (F n) (G n):=
    (actual_london_compact_odd_pair_tensor_graph μ hDim b _ _ _ _ _ _ (r n) (s n) L R (hr n).1 (hr n).2 (hs n).2
      (hSf n) (hSg n) (hOf n) (hOg n)).2
  have hQn(n:ℕ):londonEnergyPhysicalGraph (Qn n)=londonPairTensorGraph μ b (U n) (V n):=
    (actual_london_compact_odd_pair_tensor_graph μ hDim b _ _ _ _ _ _ (t n) (d n) L R (ht n).1 (ht n).2 (hd n).2
      (hSk n) (hSl n) (hOk n) (hOl n)).2
  have hPLim:Tendsto Pn atTop (𝓝 P):=by
    apply london_energy_graph_tendsto_lift μ hDim b Pn P
    simp_rw [hPn,hP]
    exact london_pair_tensor_graph_tendsto μ b hfLim hgLim
  have hQLim:Tendsto Qn atTop (𝓝 Q):=by
    apply london_energy_graph_tendsto_lift μ hDim b Qn Q
    simp_rw [hQn,hQ]
    exact london_pair_tensor_graph_tendsto μ b hkLim hlLim
  have hLeft:=hPLim.inner (𝕜:=ℝ) hQLim
  have h1:=london_atomic_unperturbed_bilinear_tendsto μ hfLim hkLim
  have h2:=london_atomic_unperturbed_bilinear_tendsto μ hgLim hlLim
  have hMassF:Tendsto (fun n=>(F n).1) atTop (𝓝 u.1):=continuous_fst.continuousAt.tendsto.comp hfLim
  have hMassG:Tendsto (fun n=>(G n).1) atTop (𝓝 v.1):=continuous_fst.continuousAt.tendsto.comp hgLim
  have hMassU:Tendsto (fun n=>(U n).1) atTop (𝓝 w.1):=continuous_fst.continuousAt.tendsto.comp hkLim
  have hMassV:Tendsto (fun n=>(V n).1) atTop (𝓝 y.1):=continuous_fst.continuousAt.tendsto.comp hlLim
  have hRhs: Tendsto (fun n=>londonAtomicUnperturbedBilinear μ (F n) (U n)*⟪(G n).1,(V n).1⟫_ℝ+
      ⟪(F n).1,(U n).1⟫_ℝ*londonAtomicUnperturbedBilinear μ (G n) (V n)) atTop
      (𝓝 (londonAtomicUnperturbedBilinear μ u w*⟪v.1,y.1⟫_ℝ+⟪u.1,w.1⟫_ℝ*londonAtomicUnperturbedBilinear μ v y)):=
    (h1.mul (hMassG.inner hMassV)).add ((hMassF.inner hMassU).mul h2)
  have HE(n:ℕ):⟪Pn n,Qn n⟫_ℝ=londonAtomicUnperturbedBilinear μ (F n) (U n)*⟪(G n).1,(V n).1⟫_ℝ+
      ⟪(F n).1,(U n).1⟫_ℝ*londonAtomicUnperturbedBilinear μ (G n) (V n):=
    actual_london_compact_odd_pair_tensor_bilinear μ hDim b _ _ _ _ _ _ _ _ _ _ _ _
      (r n) (s n) (t n) (d n) (hr n).1 (ht n).1 (hSf n) (hSg n) (hSk n) (hSl n)
      (hOf n) (hOg n) (hOk n) (hOl n)
  exact tendsto_nhds_unique (hLeft.congr HE) hRhs
#print axioms actual_london_closed_odd_pair_tensor_bilinear
end
end LondonLower
