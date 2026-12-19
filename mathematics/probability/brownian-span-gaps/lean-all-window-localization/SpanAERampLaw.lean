import SpanActualTieElimination
open Set Filter MeasureTheory
namespace BrownianSpanGlobal

noncomputable def exceptionalLo (U : ℝ → ℝ) (I : TieBoxes) (left : Bool) (q : ℝ) :=
  -sInf (increments U '' tieRegion U I left q)

noncomputable def exceptionalHi (U : ℝ → ℝ) (I : TieBoxes) (left : Bool) (q : ℝ) :=
  -sSup (increments U '' tieRegion U I left q)

theorem noAtom_measurable_twoGraphs {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (γ : Measure ℝ) [SigmaFinite γ] [NoAtoms γ]
    {a b : Ξ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ z ∂ν.prod γ, z.2∉({a z.1,b z.1} : Set ℝ) := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Ξ×ℝ => z.2∉({a z.1,b z.1} : Set ℝ)) ?_).mpr
  · exact ae_of_all _ (fun u=>by
      have h₁ : ∀ᵐ v ∂γ, v∉({a u}:Set ℝ) := by
        exact ae_iff.mpr (by simp)
      have h₂ : ∀ᵐ v ∂γ, v∉({b u}:Set ℝ) := by
        exact ae_iff.mpr (by simp)
      filter_upwards [h₁,h₂] with v hv₁ hv₂
      simpa only [mem_insert_iff,mem_singleton_iff,not_or] using
        (show v≠a u ∧ v≠b u from ⟨hv₁,hv₂⟩))
  · change MeasurableSet ({z : Ξ×ℝ | z.2=a z.1 ∨ z.2=b z.1}ᶜ)
    exact ((measurableSet_eq_fun measurable_snd (ha.comp measurable_fst)).union
      (measurableSet_eq_fun measurable_snd (hb.comp measurable_fst))).compl

/-- The independent Gaussian split of the path along the explicit rational
ramp. The two residual extrema measurability clauses are about actual strip
values of the residual path, not either of the a.s. geometric conclusions. -/
structure RampLaw {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (W : Ω → ℝ → ℝ) (I : TieBoxes) where
  residualPath : Ξ → ℝ → ℝ
  residualSample : Ω → Ξ
  shift : Ω → ℝ
  residualLaw : Measure Ξ
  normalLaw : Measure ℝ
  finiteNormal : IsFiniteMeasure normalLaw
  atomless : NoAtoms normalLaw
  jointMeasurable : Measurable (fun ω => (residualSample ω, shift ω))
  jointLaw : μ.map (fun ω => (residualSample ω, shift ω)) = residualLaw.prod normalLaw
  pathIdentity : ∀ᵐ ω ∂μ, ∀ t, W ω t = residualPath (residualSample ω) t + shift ω * I.ramp t
  residualContinuous : ∀ᵐ ω ∂μ, Continuous (residualPath (residualSample ω))
  loMeasurable : ∀ (q : ℚ) left, Measurable (fun u => exceptionalLo (residualPath u) I left q)
  hiMeasurable : ∀ (q : ℚ) left, Measurable (fun u => exceptionalHi (residualPath u) I left q)

theorem fixed_rational_box_no_tie {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (W : Ω → ℝ → ℝ) {I : TieBoxes} (hI : I.valid)
    (D : RampLaw (Ξ:=Ξ) μ W I) (q : ℚ) (left : Bool) :
    ∀ᵐ ω ∂μ, ∀ l ∈ Ioo (0:ℝ) 1, l ≠ (q:ℝ) → Extremal (W ω) left q l →
      ∀ x y, I.atPairs x y → x ∈ pairs (W ω) → y ∈ pairs (W ω) →
        lag x=l → lag y=l → False := by
  letI := D.finiteNormal
  letI := D.atomless
  have hNo : ∀ᵐ ω ∂μ, D.shift ω ∉
      ({exceptionalLo (D.residualPath (D.residualSample ω)) I left q,
        exceptionalHi (D.residualPath (D.residualSample ω)) I left q} : Set ℝ) := by
    have hm : MeasurableSet {z : Ξ×ℝ | z.2 ∉
        ({exceptionalLo (D.residualPath z.1) I left q,exceptionalHi (D.residualPath z.1) I left q} : Set ℝ)} := by
      change MeasurableSet ({z : Ξ×ℝ | z.2=exceptionalLo (D.residualPath z.1) I left q ∨
        z.2=exceptionalHi (D.residualPath z.1) I left q}ᶜ)
      exact ((measurableSet_eq_fun measurable_snd ((D.loMeasurable q left).comp measurable_fst)).union
        (measurableSet_eq_fun measurable_snd ((D.hiMeasurable q left).comp measurable_fst))).compl
    apply (ae_map_iff D.jointMeasurable.aemeasurable hm).mp
    rw [D.jointLaw]
    exact noAtom_measurable_twoGraphs _ _ (D.loMeasurable q left) (D.hiMeasurable q left)
  filter_upwards [hNo,D.pathIdentity,D.residualContinuous] with ω hshift hid hCont
  intro l hl hlq hX x y hB hx hy hLagX hLagY
  have he : W ω = fun t => D.residualPath (D.residualSample ω) t+D.shift ω*I.ramp t := funext hid
  rw [he] at hx hy hX
  exact hshift (actual_ramp_tie_in_exceptional_pair hCont hI hx hy hLagX hLagY hl hlq hB hX)

end BrownianSpanGlobal
