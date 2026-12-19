import WassersteinVoronoi
import Mathlib.Algebra.Module.ZLattice.Basic
open Set Metric Filter Topology MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace WQuad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma voronoi_has_compact_geometry {Λ : AddSubgroup E} {R : ℝ}
    (hCover : ∀ x : E,∃ l : Λ,‖x-(l:E)‖≤R) : IsCompact (voronoi Λ) := by
  apply (isCompact_closedBall (0:E) R).of_isClosed_subset (voronoi_closed Λ)
  intro x hx
  obtain ⟨l,hl⟩ := hCover x
  exact mem_closedBall_zero_iff.mpr ((hx l).trans hl)

lemma actual_minimal_voronoi_phase (Λ : AddSubgroup E) {x : E} (hx : x∈voronoi Λ) :
    ‖(x : E ⧸ Λ)‖=‖x‖ := by
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  rw [QuotientAddGroup.norm_mk]
  apply (Metric.le_infDist ⟨(0:E),Λ.zero_mem⟩).mpr
  intro l hl
  exact (hx ⟨l,hl⟩).trans_eq (dist_eq_norm x l).symm

noncomputable def uniformVoronoi (Λ : AddSubgroup E) (ν : Measure E) : Measure E :=
  (ν (voronoi Λ))⁻¹ • ν.restrict (voronoi Λ)

lemma uniform_voronoi_probability {Λ : AddSubgroup E} {ν : Measure E}
    (h0 : ν (voronoi Λ)≠0) (ht : ν (voronoi Λ)≠⊤) :
    IsProbabilityMeasure (uniformVoronoi Λ ν) := by
  constructor
  rw [uniformVoronoi,Measure.smul_apply,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h0 ht

lemma uniform_voronoi_ae {Λ : AddSubgroup E} {ν : Measure E} :
    ∀ᵐ x ∂uniformVoronoi Λ ν, x∈voronoi Λ := by
  apply ae_iff.mpr
  change uniformVoronoi Λ ν (voronoi Λ)ᶜ=0
  rw [uniformVoronoi,Measure.smul_apply,Measure.restrict_apply ((voronoi_closed Λ).measurableSet.compl)]
  simp

lemma uniform_voronoi_neg {Λ : AddSubgroup E} {ν : Measure E} [ν.IsNegInvariant] :
    (uniformVoronoi Λ ν).IsNegInvariant := by
  constructor
  have hV : (fun x : E=>-x) ⁻¹' voronoi Λ=voronoi Λ := by
    ext x
    exact voronoi_neg_iff Λ x
  change Measure.map (fun x : E=>-x) (uniformVoronoi Λ ν)=uniformVoronoi Λ ν
  unfold uniformVoronoi
  have hneg : Measurable (fun x : E=>-x) := measurable_id.neg
  have hν : Measure.map (fun x : E => -x) ν = ν :=
    (Measure.measurePreserving_neg ν).map_eq
  have hres : Measure.map (fun x : E => -x) (ν.restrict (voronoi Λ)) =
      ν.restrict (voronoi Λ) := by
    simpa only [hV,hν] using
      (Measure.restrict_map (μ := ν) hneg (voronoi_closed Λ).measurableSet).symm
  rw [Measure.map_smul,hres]

lemma uniform_voronoi_mean_zero {Λ : AddSubgroup E} {ν : Measure E} [ν.IsNegInvariant] :
    (∫ x,x ∂uniformVoronoi Λ ν)=0 := by
  letI := uniform_voronoi_neg (Λ:=Λ) (ν:=ν)
  have h := (Measure.measurePreserving_neg (uniformVoronoi Λ ν)).integral_comp (MeasurableEquiv.neg E).measurableEmbedding (fun x=>x)
  rw [integral_neg] at h
  have he : (2:ℝ) • (∫ x,x ∂uniformVoronoi Λ ν)=0 := by
    rw [two_smul]
    exact (congrArg (fun v : E=>v+(∫ x,x ∂uniformVoronoi Λ ν)) h).symm.trans (neg_add_cancel _)
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

lemma uniform_voronoi_bounded_moment {Λ : AddSubgroup E} {ν : Measure E}
    [IsFiniteMeasure (uniformVoronoi Λ ν)] {R : ℝ}
    (hCover : ∀ x : E,∃ l : Λ,‖x-(l:E)‖≤R) (n : ℕ) :
    Integrable (fun x : E=>‖x‖^n) (uniformVoronoi Λ ν) := by
  refine Integrable.of_bound ((continuous_norm.pow n).aestronglyMeasurable) (R^n) ?_
  filter_upwards [uniform_voronoi_ae (Λ:=Λ) (ν:=ν)] with x hx
  obtain ⟨l,hl⟩ := hCover x
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hx l).trans hl) n

noncomputable section
variable (Λ : AddSubgroup E)
variable [BorelSpace (E ⧸ Λ)]

noncomputable def voronoiPhaseLaw (ν : Measure E) : Measure (E ⧸ Λ) :=
  (uniformVoronoi Λ ν).map QuotientAddGroup.mk

lemma voronoi_phase_probability {ν : Measure E} [IsProbabilityMeasure (uniformVoronoi Λ ν)] :
    IsProbabilityMeasure (voronoiPhaseLaw Λ ν) :=
  Measure.isProbabilityMeasure_map QuotientAddGroup.continuous_mk.measurable.aemeasurable

lemma actual_voronoi_phase_haar [Countable Λ] [Countable Λ.op]
    [T2Space (E ⧸ Λ)] [SecondCountableTopology (E ⧸ Λ)] [PolishSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] (hΛ : IsClosed (Λ:Set E)) : (voronoiPhaseLaw Λ ν).IsAddLeftInvariant := by
  let s := voronoi Λ
  let m₀ : Measure (E ⧸ Λ) := (ν.restrict s).map QuotientAddGroup.mk
  let h := voronoi_fundamental Λ hΛ ν
  letI : HasAddFundamentalDomain Λ.op E ν := ⟨s,h⟩
  letI : AddQuotientMeasureEqMeasurePreimage ν m₀ :=
    h.addQuotientMeasureEqMeasurePreimage rfl
  letI : m₀.IsAddLeftInvariant := AddQuotientMeasureEqMeasurePreimage.addInvariantMeasure_quotient ν
  unfold voronoiPhaseLaw uniformVoronoi
  rw [Measure.map_smul]
  infer_instance

end
end WQuad
