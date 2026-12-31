import CDOpenPositiveMeasure

namespace ChenDokovic
open Set Filter
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem chartPure_interior_near {Q₀ π : QMat24 X}
    (h₀ : Q₀∈normalizedProductRays24 X) (hπ : π∈normalizedProductRays24 X)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht π∈U) :
    (U∩interior (chartSeparableOpen24 Q₀)).Nonempty := by
  have hH := normalizedProductRays_herm24 h₀
  have ht : realTrace24 Q₀=1 := h₀.choose_spec.choose_spec.2.2.2
  let x := densityChartCoordinates24 Q₀ hH ht π
  have hxU : x∈U := hUπ hH ht
  have hxS : x∈chartSeparableOpen24 Q₀ := by
    change densityChartPoint24 Q₀ x∈traceOneSeparableOpen24 X
    rw [densityChart_rightInverse_open24 Q₀ hH ht (normalizedProductRays_herm24 hπ)
      hπ.choose_spec.choose_spec.2.2.2]
    exact ⟨hπ.choose_spec.choose_spec.2.2.2,normalizedProductRays_sepOpen24 hπ⟩
  obtain ⟨r,hr⟩ := chartSeparable_interiorOpen24 h₀
  let f (t : ℝ) := (1-t) • x + t • r
  have hc : Continuous f := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hN : ∀ᶠ t in 𝓝 (0:ℝ), f t∈U :=
    hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [f] using hxU))
  obtain ⟨t,htp,htN⟩ := exists_small_positive24 (hN.and (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  exact ⟨f t,htN.1,chartSeparable_mixedInteriorOpen24 hxS hr htp htN.2.le⟩

theorem CD_sign_pattern_on_open_ball {Q₀ π : QMat24 X}
    (h₀ : Q₀∈normalizedProductRays24 X) (hπ : π∈normalizedProductRays24 X)
    (hBad : ¬ CDBipartite.PartIDimensionCriterion X)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht π∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ)
    (hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀),∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ (y : ChartVec24 X), y∈U∩interior (chartSeparableOpen24 Q₀) ∧
      ∃ (z : ChartVec24 X) (e : ℝ),0<e ∧ Metric.ball z e⊆U ∧
        ∀ x∈Metric.ball z e, chartCDPromise Q₀ x ∧ x∉chartSeparableOpen24 Q₀ ∧
          ∀ j, (MvPolynomial.eval x (p j)<0 ↔ MvPolynomial.eval y (p j)<0) ∧
            (MvPolynomial.eval x (p j)=0 ↔ MvPolynomial.eval y (p j)=0) ∧
            (0<MvPolynomial.eval x (p j) ↔ 0<MvPolynomial.eval y (p j)) := by
  classical
  let I := {j : K // ∃ x,MvPolynomial.eval x (p j)≠0}
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨y,hy,hyp⟩ := qPolynomial_choose_generic24 (fun j : I=>p j) (fun j=>j.2)
    (hU.inter isOpen_interior) (chartPure_interior_near h₀ hπ hU hUπ)
  obtain ⟨z,e,he,hB,hOut⟩ := CD_open_all_negative h₀ hπ hBad hU hUπ p hT
  refine ⟨y,hy,z,e,he,hB,?_⟩
  intro x hx
  have h := hOut x hx
  refine ⟨⟨h.1,h.2.2.2.1,h.2.2.2.2⟩,h.2.1,?_⟩
  intro j
  by_cases hNZ : ∃ a,MvPolynomial.eval a (p j)≠0
  · have hX := h.2.2.1 j hNZ
    have hY := lt_of_le_of_ne (hT y hy j) (hyp ⟨j,hNZ⟩).symm
    exact ⟨iff_of_false (not_lt_of_ge hX.le) (not_lt_of_ge hY.le),
      iff_of_false hX.ne' hY.ne',iff_of_true hX hY⟩
  · push_neg at hNZ
    simp [hNZ]

#print axioms CD_sign_pattern_on_open_ball
end
end ChenDokovic
