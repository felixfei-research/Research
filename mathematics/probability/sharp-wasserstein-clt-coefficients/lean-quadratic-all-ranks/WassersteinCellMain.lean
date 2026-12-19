import WassersteinCellWitness
open Set Filter MeasureTheory
open scoped ENNReal
namespace WQuad
noncomputable section
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
variable {S : Submodule ℝ A} (Λ : AddSubgroup S)
variable [MeasurableSpace S] [BorelSpace S] [BorelSpace (S ⧸ Λ)]

lemma basis_cover {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ S)
    (hΛ : Λ = (Submodule.span ℤ (Set.range b)).toAddSubgroup) :
    ∃ R : ℝ, ∀ x : S, ∃ l : Λ, ‖x-(l:S)‖≤R := by
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall (0:S)
  refine ⟨R,fun x => ⟨⟨ZSpan.floor b x, hΛ.symm ▸ (ZSpan.floor b x).property⟩,?_⟩⟩
  exact mem_closedBall_zero_iff.mp (hR (ZSpan.fract_mem_fundamentalDomain b x))

def Ψ₂ (m : Measure S) (v : A) : ℝ :=
  sInf {c | ∃ ν : Measure A, CellLaw Λ (voronoiPhaseLaw Λ m) v ν ∧ moment₂ ν=c}

theorem actual_rank_quadratic_cell {ι : Type*} [Fintype ι] [Countable Λ] [Countable Λ.op]
    [T2Space (S ⧸ Λ)] [SecondCountableTopology (S ⧸ Λ)] [PolishSpace S]
    (b : Module.Basis ι ℝ S)
    (hb : Λ = (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    (hΛ : IsClosed (Λ : Set S)) (m : Measure S) [m.IsAddHaarMeasure] [m.IsNegInvariant]
    (hm : m ≠ 0) (v : A) :
    Ψ₂ Λ m v = ‖v‖^2+(m.real (voronoi Λ))⁻¹*(∫ z in voronoi Λ, ‖z‖^2 ∂m) := by
  obtain ⟨R,hcover⟩ := basis_cover Λ b hb
  have hV := voronoi_has_compact_geometry (Λ:=Λ) hcover
  have hfin := hV.measure_lt_top (μ:=m)
  have h0 := (voronoi_fundamental Λ hΛ m).measure_ne_zero hm
  letI := uniform_voronoi_probability (Λ:=Λ) h0 hfin.ne
  letI := actual_voronoi_phase_haar Λ (ν:=m) hΛ
  have hh := uniform_voronoi_bounded_moment (Λ:=Λ) (ν:=m) hcover 2
  have hh' := cell_witness Λ (m:=m) hcover v
  have hl : ∀ q ∈ {c | ∃ ν : Measure A, CellLaw Λ (voronoiPhaseLaw Λ m) v ν ∧ moment₂ ν=c},
      ‖v‖^2+moment₂ (uniformVoronoi Λ m) ≤ q := by
    rintro q ⟨ν,hadm,rfl⟩
    exact cell_lower Λ hh hadm
  have huw : ‖v‖^2+moment₂ (uniformVoronoi Λ m) ∈
      {c | ∃ ν : Measure A, CellLaw Λ (voronoiPhaseLaw Λ m) v ν ∧ moment₂ ν=c} :=
    ⟨cellWitness Λ m v, hh'.1,hh'.2⟩
  have hcost : Ψ₂ Λ m v = ‖v‖^2+moment₂ (uniformVoronoi Λ m) :=
    le_antisymm (csInf_le ⟨_,hl⟩ huw) (le_csInf ⟨_,huw⟩ hl)
  rw [hcost,moment₂,uniformVoronoi,integral_smul_measure,ENNReal.toReal_inv]
  rfl
end
end WQuad
