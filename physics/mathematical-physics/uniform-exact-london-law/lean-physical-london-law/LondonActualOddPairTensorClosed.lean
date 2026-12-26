import LondonActualOddPairTensorCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_pair_tensor_graph_tendsto (b:OrthonormalBasis I ℝ E)
    {u v:ℕ→LondonAtomicH1Graph μ}{a c:LondonAtomicH1Graph μ}
    (hu:Tendsto u atTop (𝓝 a))(hv:Tendsto v atTop (𝓝 c)):
    Tendsto (fun n=>londonPairTensorGraph μ b (u n) (v n)) atTop (𝓝 (londonPairTensorGraph μ b a c)):=by
  have hF:Tendsto (fun n=>(u n).1) atTop (𝓝 a.1):=continuous_fst.continuousAt.tendsto.comp hu
  have hDF:Tendsto (fun n=>(u n).2) atTop (𝓝 a.2):=continuous_snd.continuousAt.tendsto.comp hu
  have hG:Tendsto (fun n=>(v n).1) atTop (𝓝 c.1):=continuous_fst.continuousAt.tendsto.comp hv
  have hDG:Tendsto (fun n=>(v n).2) atTop (𝓝 c.2):=continuous_snd.continuousAt.tendsto.comp hv
  have hm:=actual_london_l2_tensor_tendsto μ hF hG
  have hl:Tendsto (fun n=>fun j:I=>londonL2Tensor μ (londonAtomicComponent μ (b j) (u n).2) (v n).1) atTop
      (𝓝 (fun j:I=>londonL2Tensor μ (londonAtomicComponent μ (b j) a.2) c.1)):=by
    rw [tendsto_pi_nhds]
    intro j
    exact actual_london_l2_tensor_tendsto μ ((londonAtomicComponent μ (b j)).continuous.continuousAt.tendsto.comp hDF) hG
  have hr:Tendsto (fun n=>fun j:I=>londonL2Tensor μ (u n).1 (londonAtomicComponent μ (b j) (v n).2)) atTop
      (𝓝 (fun j:I=>londonL2Tensor μ a.1 (londonAtomicComponent μ (b j) c.2))):=by
    rw [tendsto_pi_nhds]
    intro j
    exact actual_london_l2_tensor_tendsto μ hF ((londonAtomicComponent μ (b j)).continuous.continuousAt.tendsto.comp hDG)
  exact hm.prodMk_nhds (hl.prodMk_nhds hr)

/-- Every actual odd pair of local closed one-body H¹ orbitals has a
unique physical odd/odd two-body energy graph realization, with the
exact product L² wave and all six Cartesian derivative components.
The independent local Dirichlet domains are retained in the limit. -/
theorem actual_london_odd_pair_tensor_closed (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (L R:ℝ)(hL:0<L)(hR:0<R)
    (u v:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ L)(hv:v∈londonAtomicDirichlet μ R)
    (hOu:londonAtomicReflection μ u= -u)(hOv:londonAtomicReflection μ v= -v):
    ∃!z:LondonOddH μ hDim b,z∈londonOddDirichletSubspace μ hDim b L R ∧
      londonEnergyPhysicalGraph z=londonPairTensorGraph μ b u v:=by
  obtain ⟨f,hf,hF,r,hr,hOf,hSf,hfLim⟩:=actual_london_odd_atomic_core_density μ L hL u hu hOu
  obtain ⟨g,hg,hG,s,hs,hOg,hSg,hgLim⟩:=actual_london_odd_atomic_core_density μ R hR v hv hOv
  let z:=fun n:ℕ=>londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)
    (londonCompactAtomicTensor (f n) (g n) (hf n) (hg n) (r n) (s n) (hr n).1 (hSf n) (hSg n) (hOf n) (hOg n))
  let G:LondonOddH μ hDim b→L[ℝ] LondonPhysicalH1Graph μ I:=londonEnergyPhysicalGraph
  let V:=londonOddDirichletSubspace μ hDim b L R
  let t:=londonPairTensorGraph μ b u v
  have hZ(n:ℕ):z n∈V ∧ G (z n)=londonPairTensorGraph μ b (londonAtomicLiteralGraph μ (f n) (hf n) (hF n))
      (londonAtomicLiteralGraph μ (g n) (hg n) (hG n)):=
    actual_london_compact_odd_pair_tensor_graph μ hDim b (f n) (g n) (hf n) (hg n) (hF n) (hG n)
      (r n) (s n) L R (hr n).1 (hr n).2 (hs n).2 (hSf n) (hSg n) (hOf n) (hOg n)
  have H:=london_pair_tensor_graph_tendsto μ b hfLim hgLim
  have hT:Tendsto (fun n=>G (z n)) atTop (𝓝 t):=by
    simpa only [hZ _ |>.2] using H
  have hClosed:IsClosed (range G):=(actual_london_closed_physical_H1_graph (μ:=μ) (hDim:=hDim) (b:=b)).1
  have ht:t∈range G:=hClosed.mem_of_tendsto hT (Eventually.of_forall (fun n=>mem_range_self (z n)))
  obtain ⟨w,hw⟩:=ht
  have hWlim:Tendsto z atTop (𝓝 w):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H0:Tendsto (fun n=>‖G (z n)-G w‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp (hw ▸ hT)
    apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using H0.const_mul 2)
    intro n
    rw [←map_sub]
    exact london_energy_graph_inverse_bound (z n-w)
  have hwV:w∈V:=(london_odd_dirichlet_closed μ hDim b L R).mem_of_tendsto hWlim (Eventually.of_forall (fun n=>(hZ n).1))
  refine ⟨w,⟨hwV,hw⟩,?_⟩
  intro w' hw'
  have HE:G (w'-w)=0:=by rw [map_sub,hw'.2,hw]; exact sub_self _
  have Hineq:=london_energy_graph_inverse_bound (w'-w)
  rw [HE,norm_zero,mul_zero] at Hineq
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hineq (norm_nonneg _)))
#print axioms actual_london_odd_pair_tensor_closed
end
end LondonLower
