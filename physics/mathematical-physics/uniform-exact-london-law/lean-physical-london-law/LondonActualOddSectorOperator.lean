import LondonActualOddFriedrichsInverse
import LondonFormOperatorBridge

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace LinearPMap
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- The genuine closed odd/odd real L² sector of the physical two-atom
Hilbert space, not the completed energy space itself. -/
def londonOddL2Sector : Submodule ℝ (Lp ℝ 2 (μ.prod μ)) where
  carrier := {f | londonL2IsOddPair μ f}
  zero_mem' := by intro side; simp
  add_mem' := by
    intro x y hx hy side
    change londonL2IsOddPair μ x at hx
    change londonL2IsOddPair μ y at hy
    rw [map_add,hx side,hy side,neg_add]
  smul_mem' := by
    intro a x hx side
    change londonL2IsOddPair μ x at hx
    rw [map_smul,hx side,smul_neg]

lemma londonOddL2Sector_closed : IsClosed (londonOddL2Sector μ : Set (Lp ℝ 2 (μ.prod μ))) := by
  change IsClosed {f:Lp ℝ 2 (μ.prod μ) | ∀side:Bool,londonL2Flip μ side f = -f}
  rw [show {f:Lp ℝ 2 (μ.prod μ) | ∀side:Bool,londonL2Flip μ side f = -f} =
    ⋂side:Bool,{f:Lp ℝ 2 (μ.prod μ) | londonL2Flip μ side f = -f} by ext f; simp]
  exact isClosed_iInter (fun side=>isClosed_eq (londonL2Flip μ side).continuous continuous_id.neg)

instance londonOddL2Sector_complete : CompleteSpace (londonOddL2Sector μ) := by
  letI : IsClosed (londonOddL2Sector μ : Set (Lp ℝ 2 (μ.prod μ))) := londonOddL2Sector_closed μ
  exact IsClosed.completeSpace_coe

def londonOddPhysicalEmbedding (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    LondonActualEnergyHilbert μ hDim b →L[ℝ] londonOddL2Sector μ :=
  (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)).codRestrict (londonOddL2Sector μ)
    (fun u=>actual_london_completed_wave_odd_pair μ u)

lemma londonOddPhysicalEmbedding_coe (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (u:LondonActualEnergyHilbert μ hDim b) :
    ((londonOddPhysicalEmbedding μ hDim b u : londonOddL2Sector μ):Lp ℝ 2 (μ.prod μ)) =
      londonEnergyL2Embedding u := rfl

theorem londonOddPhysicalEmbedding_injective (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    Function.Injective (londonOddPhysicalEmbedding μ hDim b) := by
  intro u v h
  apply actual_london_energy_l2_embedding_injective
  exact congrArg Subtype.val h

/-- Compact odd/odd wavefunctions are dense in the genuine closed L²
sector, making the physical form embedding densely ranged. -/
theorem londonOddPhysicalEmbedding_dense (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    DenseRange (londonOddPhysicalEmbedding μ hDim b) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨ψ,hNear⟩:=actual_london_odd_pair_l2_core_dense μ hDim b
    (f:Lp ℝ 2 (μ.prod μ)) f.property hε
  let u:=londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b) ψ
  refine ⟨u,?_⟩
  rw [dist_eq_norm,Submodule.coe_norm,Submodule.coe_sub,londonOddPhysicalEmbedding_coe]
  rw [(actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)).2.2 ψ]
  exact hNear

def londonActualOddOperator (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    londonOddL2Sector μ →ₗ.[ℝ] londonOddL2Sector μ :=
  LondonOperator.formOperator (londonOddPhysicalEmbedding μ hDim b)
    (londonOddPhysicalEmbedding_dense μ hDim b)

def londonActualOddOperatorInverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    londonOddL2Sector μ →L[ℝ] londonOddL2Sector μ :=
  LondonOperator.formResolvent (londonOddPhysicalEmbedding μ hDim b)

def londonOddPhysicalC6Source (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1) :
    londonOddL2Sector μ :=
  let hSrc:=actual_london_c6_physical_source μ hDim e he
  ⟨londonC6SourceLp μ hDim e he,
    london_l2_toLp_odd_pair μ _ hSrc.1 hSrc.2.2.2.1 hSrc.2.2.2.2⟩

/-- This is a genuine self-adjoint operator on odd/odd L², rather than
merely a symmetric single-valued graph. -/
theorem actual_london_odd_operator_selfadjoint (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    IsSelfAdjoint (londonActualOddOperator μ hDim b) :=
  LondonOperator.formOperator_selfadjoint _ _

/-- Its operator graph is precisely the previously constructed physical
Friedrichs graph, with the same literal shifted Coulomb form and actual
L² realization. -/
theorem actual_london_odd_operator_friedrichs_graph (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y:londonOddL2Sector μ) :
    (x,y) ∈ (londonActualOddOperator μ hDim b).graph ↔
      londonOddFriedrichsGraph μ hDim b (x:Lp ℝ 2 (μ.prod μ)) (y:Lp ℝ 2 (μ.prod μ)) := by
  unfold londonActualOddOperator
  rw [LondonOperator.formOperator_graph_iff]
  constructor
  · rintro ⟨u,hu,hU⟩
    refine ⟨y.property,u,congrArg Subtype.val hu,?_⟩
    intro v
    rw [hU v,Submodule.coe_inner,londonOddPhysicalEmbedding_coe]
  · rintro ⟨_,u,hu,hU⟩
    refine ⟨u,Subtype.ext hu,?_⟩
    intro v
    rw [Submodule.coe_inner,londonOddPhysicalEmbedding_coe]
    exact hU v

/-- The spectral gap of the physical odd operator and exact bounded
inverse identity are inherited from the literal closed form. -/
theorem actual_london_odd_operator_gap_inverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) :
    (∀ x:(londonActualOddOperator μ hDim b).domain,
      (3/4:ℝ)*‖(x:londonOddL2Sector μ)‖^2≤
        ⟪londonActualOddOperator μ hDim b x,(x:londonOddL2Sector μ)⟫_ℝ) ∧
    (∀ x y:londonOddL2Sector μ,
      (x,y)∈(londonActualOddOperator μ hDim b).graph↔londonActualOddOperatorInverse μ hDim b y=x) := by
  refine ⟨?_,?_⟩
  · intro x
    let A:=londonActualOddOperator μ hDim b
    have hg:=A.mem_graph x
    have h := (actual_london_odd_operator_friedrichs_graph μ hDim b (x:londonOddL2Sector μ) (A x)).1 hg
    have H := (actual_london_friedrichs_graph_symmetry_gap μ hDim b _ _ _ _ h h).2
    rw [Submodule.coe_norm,Submodule.coe_inner]
    exact H
  · intro x y
    unfold londonActualOddOperator londonActualOddOperatorInverse LondonOperator.formOperator
    exact LondonOperator.rangeInverse_graph _ _ _ _

/-- The actual canonical London coefficient equals the conventional
positive inverse pairing of the self-adjoint shifted two-atom
Coulomb operator in its odd/odd real L² sector. -/
theorem actual_london_C6_selfadjoint_operator_inverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (e:E)(he:‖e‖=1):
    let A:=londonActualOddOperator μ hDim b
    let source:=londonOddPhysicalC6Source μ hDim e he
    let R:=londonActualOddOperatorInverse μ hDim b
    IsSelfAdjoint A ∧ (R source,source)∈A.graph ∧
      londonActualCanonicalC6 μ hDim b e he=⟪source,R source⟫_ℝ := by
  intro A source R
  have hg:(R source,source)∈A.graph:=
    ((actual_london_odd_operator_gap_inverse μ hDim b).2 _ _).2 rfl
  have hphys: londonOddFriedrichsGraph μ hDim b (R source:Lp ℝ 2 (μ.prod μ)) (source:Lp ℝ 2 (μ.prod μ)):=
    (actual_london_odd_operator_friedrichs_graph μ hDim b _ _).1 hg
  have hF:=actual_london_canonical_C6_friedrichs_inverse μ hDim b e he
  have hEq:(R source:Lp ℝ 2 (μ.prod μ))=londonOddFriedrichsInverse μ hDim b (londonC6SourceLp μ hDim e he):=
    hF.2.1 _ |>.mp hphys
  refine ⟨actual_london_odd_operator_selfadjoint μ hDim b,hg,?_⟩
  rw [Submodule.coe_inner,hEq]
  exact hF.2.2

#print axioms londonOddPhysicalEmbedding_injective
#print axioms londonOddPhysicalEmbedding_dense
#print axioms actual_london_odd_operator_selfadjoint
#print axioms actual_london_odd_operator_friedrichs_graph
#print axioms actual_london_odd_operator_gap_inverse
#print axioms actual_london_C6_selfadjoint_operator_inverse
end
end LondonLower
