import LondonActualOddL2CoreDensity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Physical shifted two-atom Coulomb Schrödinger operator in its
Friedrichs form realization on the odd/odd L² sector: x lies in the
actual closed H1 form domain (proved by graph closure), and its
energy pairing with every form-domain test equals the L² pairing
with y. No unrelated operator is introduced by this definition. -/
def londonOddFriedrichsGraph (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y:Lp ℝ 2 (μ.prod μ)):Prop:=
    londonL2IsOddPair μ y ∧ ∃u:LondonActualEnergyHilbert μ hDim b,
      londonEnergyL2Embedding u=x ∧ ∀v:LondonActualEnergyHilbert μ hDim b,
        ⟪u,v⟫_ℝ=⟪y,londonEnergyL2Embedding v⟫_ℝ

def londonOddFriedrichsFormInverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:Lp ℝ 2 (μ.prod μ)):LondonActualEnergyHilbert μ hDim b:=
    (InnerProductSpace.toDual ℝ (LondonActualEnergyHilbert μ hDim b)).symm
      ((innerSL ℝ y).comp (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)))

def londonOddFriedrichsInverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:Lp ℝ 2 (μ.prod μ)):Lp ℝ 2 (μ.prod μ):=londonEnergyL2Embedding (londonOddFriedrichsFormInverse μ hDim b y)

lemma london_odd_friedrichs_inverse_identity (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(y:Lp ℝ 2 (μ.prod μ))
    (v:LondonActualEnergyHilbert μ hDim b):
    ⟪londonOddFriedrichsFormInverse μ hDim b y,v⟫_ℝ=⟪y,londonEnergyL2Embedding v⟫_ℝ:=by
  unfold londonOddFriedrichsFormInverse
  exact InnerProductSpace.toDual_symm_apply

/-- For every physical odd source, the weak Friedrichs operator graph
has a unique inverse wavefunction, given concretely by the now actual
Riesz form inverse. -/
theorem actual_london_friedrichs_inverse_graph_iff (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y:Lp ℝ 2 (μ.prod μ)):
    londonOddFriedrichsGraph μ hDim b x y ↔ londonL2IsOddPair μ y ∧ x=londonOddFriedrichsInverse μ hDim b y:=by
  constructor
  · rintro ⟨hOdd,u,hU,hEq⟩
    let w:=londonOddFriedrichsFormInverse μ hDim b y
    have hW:∀v:LondonActualEnergyHilbert μ hDim b,⟪w,v⟫_ℝ=⟪y,londonEnergyL2Embedding v⟫_ℝ:=london_odd_friedrichs_inverse_identity μ hDim b y
    have H:⟪u-w,u-w⟫_ℝ=0:=by rw [inner_sub_left,hEq,hW,_root_.sub_self]
    rw [real_inner_self_eq_norm_sq] at H
    have hu:u=w:=sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero H))
    exact ⟨hOdd,by rw [←hU,hu];rfl⟩
  · rintro ⟨hOdd,hX⟩
    exact ⟨hOdd,londonOddFriedrichsFormInverse μ hDim b y,hX.symm,london_odd_friedrichs_inverse_identity μ hDim b y⟩

lemma london_odd_l2_sub (f g:Lp ℝ 2 (μ.prod μ))(hf:londonL2IsOddPair μ f)(hg:londonL2IsOddPair μ g):londonL2IsOddPair μ (f-g):=by
  intro side
  rw [map_sub,hf,hg]
  abel

/-- The form-defined physical operator is single valued. The crucial
orthogonality argument uses actual L² density of the compact odd
core in the physical odd sector, proved independently. -/
theorem actual_london_friedrichs_graph_single_valued (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y z:Lp ℝ 2 (μ.prod μ))
    (hy:londonOddFriedrichsGraph μ hDim b x y)(hz:londonOddFriedrichsGraph μ hDim b x z):y=z:=by
  obtain ⟨hyOdd,u,hu,hU⟩:=hy
  obtain ⟨hzOdd,w,hw,hW⟩:=hz
  have huEq:u=w:=actual_london_energy_l2_embedding_injective (hu.trans hw.symm)
  have hOrth:∀v:LondonActualEnergyHilbert μ hDim b,⟪y-z,londonEnergyL2Embedding v⟫_ℝ=0:=by
    intro v
    rw [inner_sub_left,←hU v,←hW v,huEq,_root_.sub_self]
  let F:=y-z
  have hFOdd:londonL2IsOddPair μ F:=london_odd_l2_sub μ y z hyOdd hzOdd
  have hF0:F=0:=by
    by_contra hF
    have hp:0<‖F‖:=norm_pos_iff.mpr hF
    obtain ⟨ψ,hNear⟩:=actual_london_odd_pair_l2_core_dense μ hDim b F hFOdd (show 0<‖F‖/2 by positivity)
    have hEmbed:∀ψ:LondonCompactOddPair E,londonEnergyL2Embedding (londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b) ψ)=londonCorePairLp μ hDim b ψ:=
      (actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)).2.2
    have H:=hOrth (londonActualCompactEnergyEmbed ψ)
    rw [hEmbed] at H
    change ⟪F,londonCorePairLp μ hDim b ψ⟫_ℝ=0 at H
    have HN:=norm_sub_sq_real F (londonCorePairLp μ hDim b ψ)
    rw [H] at HN
    have H2:=pow_le_pow_left₀ (norm_nonneg _) hNear.le 2
    nlinarith only [HN,H2,sq_nonneg ‖londonCorePairLp μ hDim b ψ‖,sq_pos_of_pos hp]
  exact sub_eq_zero.mp hF0

/-- Symmetry and positive shift of the actual single-valued physical
Friedrichs graph, with its proven 3/4 odd/odd spectral lower bound. -/
theorem actual_london_friedrichs_graph_symmetry_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (x y x' y':Lp ℝ 2 (μ.prod μ))
    (h:londonOddFriedrichsGraph μ hDim b x y)(h':londonOddFriedrichsGraph μ hDim b x' y'):
    ⟪y,x'⟫_ℝ=⟪x,y'⟫_ℝ ∧ (3/4:ℝ)*‖x‖^2≤⟪y,x⟫_ℝ:=by
  obtain ⟨_,u,hu,hU⟩:=h
  obtain ⟨_,w,hw,hW⟩:=h'
  refine ⟨?_,?_⟩
  · calc
      _=⟪u,w⟫_ℝ:=by rw [←hw,←hU w]
      _=⟪w,u⟫_ℝ:=real_inner_comm _ _
      _=⟪y',londonEnergyL2Embedding u⟫_ℝ:=hW u
      _=⟪x,y'⟫_ℝ:=by rw [hu];exact real_inner_comm _ _
  · rw [←hu,←hU u,real_inner_self_eq_norm_sq]
    linarith only [actual_london_energy_hilbert_gap μ hDim b u]

/-- Exact canonical C6 coefficient equals the actual shifted
Schrödinger Friedrichs inverse pairing on the genuine dipole source.
The inverse here is the unique wavefunction in the proven physical
closed form graph; it is not an assumed external spectral scalar. -/
theorem actual_london_canonical_C6_friedrichs_inverse (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1):
    let source:=londonC6SourceLp μ hDim e he
    let w:=londonOddFriedrichsInverse μ hDim b source
    londonOddFriedrichsGraph μ hDim b w source ∧
    (∀x,londonOddFriedrichsGraph μ hDim b x source↔x=w) ∧
    londonActualCanonicalC6 μ hDim b e he=⟪source,w⟫_ℝ:=by
  intro source w
  have hSrc:=actual_london_c6_physical_source μ hDim e he
  have hOdd:londonL2IsOddPair μ source:=london_l2_toLp_odd_pair μ _ hSrc.1 hSrc.2.2.2.1 hSrc.2.2.2.2
  refine ⟨(actual_london_friedrichs_inverse_graph_iff μ hDim b w source).2 ⟨hOdd,rfl⟩,?_,rfl⟩
  intro x
  rw [actual_london_friedrichs_inverse_graph_iff]
  exact ⟨fun h=>h.2,fun h=>⟨hOdd,h⟩⟩

#print axioms actual_london_friedrichs_inverse_graph_iff
#print axioms actual_london_friedrichs_graph_single_valued
#print axioms actual_london_friedrichs_graph_symmetry_gap
#print axioms actual_london_canonical_C6_friedrichs_inverse
end
end LondonLower
