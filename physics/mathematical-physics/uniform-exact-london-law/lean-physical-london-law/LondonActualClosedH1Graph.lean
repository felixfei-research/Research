import LondonActualEnergyInjectivity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

abbrev LondonPhysicalH1Graph (μ:Measure E) (I:Type*):=Lp ℝ 2 (μ.prod μ) × ((I→Lp ℝ 2 (μ.prod μ))×(I→Lp ℝ 2 (μ.prod μ)))

def londonEnergyPhysicalGraph:LondonActualEnergyHilbert μ hDim b→L[ℝ] LondonPhysicalH1Graph μ I:=
  (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)).prod
    ((ContinuousLinearMap.pi (fun j:I=>londonEnergyDirL2 (μ:=μ) (hDim:=hDim) (b:=b) j true)).prod
      (ContinuousLinearMap.pi (fun j:I=>londonEnergyDirL2 (μ:=μ) (hDim:=hDim) (b:=b) j false)))

lemma london_energy_graph_apply (u:LondonActualEnergyHilbert μ hDim b):
    londonEnergyPhysicalGraph u=(londonEnergyL2Embedding u,(fun j:I=>londonEnergyDirL2 j true u),(fun j:I=>londonEnergyDirL2 j false u)):=rfl

lemma london_energy_graph_inverse_bound (u:LondonActualEnergyHilbert μ hDim b):‖u‖≤2*‖londonEnergyPhysicalGraph u‖:=by
  let G:=londonEnergyPhysicalGraph u
  have hI:Fintype.card I=3:=by rw [←Module.finrank_eq_card_basis b.toBasis,hDim]
  have hM:‖londonEnergyL2Embedding u‖≤‖G‖:=norm_fst_le G
  have hL:∀j:I,‖londonEnergyDirL2 j true u‖≤‖G‖:=fun j=>(norm_le_pi_norm G.2.1 j).trans ((norm_fst_le G.2).trans (norm_snd_le G))
  have hR:∀j:I,‖londonEnergyDirL2 j false u‖≤‖G‖:=fun j=>(norm_le_pi_norm G.2.2 j).trans ((norm_snd_le G.2).trans (norm_snd_le G))
  have hM2:=pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hL2:(∑j:I,‖londonEnergyDirL2 j true u‖^2)≤3*‖G‖^2:=by
    have H:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset I))=>pow_le_pow_left₀ (norm_nonneg _) (hL j) 2)
    rw [Finset.sum_const,Finset.card_univ,hI,nsmul_eq_mul] at H
    exact_mod_cast H
  have hR2:(∑j:I,‖londonEnergyDirL2 j false u‖^2)≤3*‖G‖^2:=by
    have H:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset I))=>pow_le_pow_left₀ (norm_nonneg _) (hR j) 2)
    rw [Finset.sum_const,Finset.card_univ,hI,nsmul_eq_mul] at H
    exact_mod_cast H
  have H:=(actual_london_completed_energy_H1_equivalence u).2
  change ‖u‖^2≤(1/2:ℝ)*((∑j:I,‖londonEnergyDirL2 j true u‖^2)+(∑j:I,‖londonEnergyDirL2 j false u‖^2))+‖londonEnergyL2Embedding u‖^2 at H
  have h0:0≤‖u‖:=norm_nonneg _
  have h1:0≤‖G‖:=norm_nonneg _
  change ‖u‖≤2*‖G‖
  nlinarith only [H,hL2,hR2,hM2,h0,h1]

def londonLiteralPairGraph (f:LondonEnergyCarrier μ hDim b):LondonPhysicalH1Graph μ I:=
  (londonCoreL2 f,(fun j:I=>londonCoreDirL2 f j true),(fun j:I=>londonCoreDirL2 f j false))

lemma london_energy_graph_core_exact (f:LondonEnergyCarrier μ hDim b):
    londonEnergyPhysicalGraph (londonEnergyCompletionEmbed f)=londonLiteralPairGraph f:=by
  rw [london_energy_graph_apply]
  unfold londonLiteralPairGraph
  rw [show londonEnergyL2Embedding (londonEnergyCompletionEmbed f)=londonCoreL2 f from london_energy_l2_embedding_core f]
  congr 1;congr 1 <;> funext j <;> exact london_energy_dir_readout_core f j _

/-- The actual energy completion is exactly the closed H1 graph of
compact C1 physical odd/odd wavefunctions and their six actual
Cartesian derivatives. This is a concrete Friedrichs form-domain
closure statement, rather than merely existence of an abstract H. -/
theorem actual_london_closed_physical_H1_graph:
    IsClosed (range (londonEnergyPhysicalGraph (μ:=μ) (hDim:=hDim) (b:=b))) ∧
    range (londonEnergyPhysicalGraph (μ:=μ) (hDim:=hDim) (b:=b))=
      closure (range (londonLiteralPairGraph (μ:=μ) (hDim:=hDim) (b:=b))):=by
  let G:LondonActualEnergyHilbert μ hDim b→L[ℝ] LondonPhysicalH1Graph μ I:=londonEnergyPhysicalGraph
  let e:LondonEnergyCarrier μ hDim b→ₗᵢ[ℝ] LondonActualEnergyHilbert μ hDim b:=londonEnergyCompletionEmbed
  let L:LondonEnergyCarrier μ hDim b→LondonPhysicalH1Graph μ I:=londonLiteralPairGraph
  have hAnti:AntilipschitzWith 2 G:=AntilipschitzWith.of_le_mul_dist (fun x y=>by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact london_energy_graph_inverse_bound (x-y))
  have hClosed:IsClosed (range G):=hAnti.isClosed_range G.uniformContinuous
  refine ⟨hClosed,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨u,hu⟩:=hy
    rw [←hu]
    have hDense:DenseRange e:=Completion.denseRange_coe
    have hClosure:IsClosed {v:LondonActualEnergyHilbert μ hDim b|G v∈closure (range L)}:=isClosed_closure.preimage G.continuous
    exact hDense.induction_on u hClosure (fun f=>subset_closure ⟨f,(london_energy_graph_core_exact f).symm⟩)
  · apply closure_minimal _ hClosed
    intro y hy
    obtain ⟨f,hf⟩:=hy
    exact ⟨e f,(london_energy_graph_core_exact f).trans hf⟩

#print axioms actual_london_closed_physical_H1_graph
end
end LondonLower
