import CriticalRange.HLYRootedTerminalEdgeProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-! Literal anchored occupation and the finite joint-hit Tonelli identity.
The last comparison explicitly takes the actual joint sample-input
interface; this is not a claim that the old law has already been
transported to that interface. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange

variable {Ω V E : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
variable [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def hlyLiteralAnchorHit (X : Ω → V → E) (t : V) (r : ℝ) (ω : Ω) : Set V :=
  {z | ‖X ω z - X ω t‖ ≤ r}

def hlyLiteralAnchoredOccupation (ν : Measure V) (X : Ω → V → E)
    (t : V) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ν (hlyLiteralAnchorHit X t r ω)

def hlyLiteralFixedSampleHit {I : Type*} (X : Ω → V → E)
    (t : V) (r : ℝ) (z : I → V) : Set Ω :=
  {ω | ∀ j, ‖X ω (z j) - X ω t‖ ≤ r}

theorem hly_literal_anchor_hit_measurable (X : Ω → V → E) (hX : Measurable (Function.uncurry X))
    (t : V) (r : ℝ) (ω : Ω) : MeasurableSet (hlyLiteralAnchorHit X t r ω) := by
  have hx : Measurable (X ω) := hX.comp (measurable_const.prodMk measurable_id)
  exact measurableSet_le (hx.sub measurable_const).norm measurable_const

theorem hly_literal_fixed_sample_joint_measurable {I : Type*} [Fintype I]
    (X : Ω → V → E) (hX : Measurable (Function.uncurry X)) (t : V) (r : ℝ) :
    MeasurableSet {u : Ω × (I → V) | u.1 ∈ hlyLiteralFixedSampleHit X t r u.2} := by
  have hEq : {u : Ω × (I → V) | u.1 ∈ hlyLiteralFixedSampleHit X t r u.2} =
      ⋂ j : I, {u : Ω × (I → V) | ‖X u.1 (u.2 j) - X u.1 t‖ ≤ r} := by
    ext u
    simp only [hlyLiteralFixedSampleHit, mem_setOf_eq, mem_iInter]
  rw [hEq]
  refine MeasurableSet.iInter (fun j => ?_)
  have hy : Measurable (fun u : Ω × (I → V) => X u.1 (u.2 j)) :=
    hX.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have ht : Measurable (fun u : Ω × (I → V) => X u.1 t) :=
    hX.comp (measurable_fst.prodMk measurable_const)
  exact measurableSet_le (hy.sub ht).norm measurable_const

/-- The actual unsmoothed occupation, for any finite number of integrated
parameter labels and no independence assumption on the field. -/
theorem hly_literal_anchored_occupation_moment_tonelli {I : Type*} [Fintype I]
    (P : Measure Ω) [SigmaFinite P] (ν : Measure V) [SigmaFinite ν]
    (X : Ω → V → E) (hX : Measurable (Function.uncurry X)) (t : V) (r : ℝ) :
    (∫⁻ ω, (hlyLiteralAnchoredOccupation ν X t r ω) ^ Fintype.card I ∂P) =
      ∫⁻ z : I → V, P (hlyLiteralFixedSampleHit X t r z) ∂(Measure.pi fun _ : I => ν) := by
  let M := Measure.pi (fun _ : I => ν)
  let S : Set (Ω × (I → V)) := {u | u.1 ∈ hlyLiteralFixedSampleHit X t r u.2}
  let F := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hS : MeasurableSet S := hly_literal_fixed_sample_joint_measurable X hX t r
  have hF : Measurable F := measurable_const.indicator hS
  have hleft (ω : Ω) :
      (∫⁻ z, F (ω,z) ∂M) = (hlyLiteralAnchoredOccupation ν X t r ω) ^ Fintype.card I := by
    let U : Set (I → V) := Set.univ.pi fun _ => hlyLiteralAnchorHit X t r ω
    have hm : MeasurableSet U :=
      MeasurableSet.univ_pi (fun _ => hly_literal_anchor_hit_measurable X hX t r ω)
    have hU (z : I → V) : (ω,z) ∈ S ↔ z ∈ U := by
      simp only [S, U, hlyLiteralFixedSampleHit, hlyLiteralAnchorHit, mem_setOf_eq, Set.mem_pi,
        mem_univ, forall_true_left]
    have hf (z : I → V) : F (ω,z) = U.indicator (fun _ => (1 : ℝ≥0∞)) z := by
      by_cases hz : z ∈ U
      · simp only [F, indicator_of_mem ((hU z).2 hz), indicator_of_mem hz]
      · simp only [F, indicator_of_notMem (fun h => hz ((hU z).1 h)), indicator_of_notMem hz]
    rw [lintegral_congr hf, lintegral_indicator hm, setLIntegral_one]
    unfold U M hlyLiteralAnchoredOccupation
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  have hright (z : I → V) : (∫⁻ ω, F (ω,z) ∂P) = P (hlyLiteralFixedSampleHit X t r z) := by
    have hm : MeasurableSet (hlyLiteralFixedSampleHit X t r z) :=
      hS.preimage (measurable_id.prodMk measurable_const)
    change (∫⁻ ω, (hlyLiteralFixedSampleHit X t r z).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = _
    rw [lintegral_indicator hm, setLIntegral_one]
  calc
    _ = ∫⁻ ω, ∫⁻ z, F (ω,z) ∂M ∂P := lintegral_congr (fun ω => (hleft ω).symm)
    _ = ∫⁻ u, F u ∂(P.prod M) := (lintegral_prod F hF.aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ ω, F (ω,z) ∂P ∂M := lintegral_prod_symm F hF.aemeasurable
    _ = _ := lintegral_congr hright

def hlyTerminalHitCoeff (d p : ℕ) (w : ℕ → ℝ) : ℝ :=
  Real.exp (-((((2 : ℕ) ^ p) * d : ℕ) : ℝ) / 6) *
    hlyTerminalRootBirthProduct (fun u => (u / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d) w p

private theorem hly_terminal_hit_coeff_nonneg (d p : ℕ) (w : ℕ → ℝ) (hW : ∀ k, 0 < w k) :
    0 ≤ hlyTerminalHitCoeff d p w := by
  have h (k : ℕ) : 0 ≤ (w k / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d :=
    pow_nonneg (div_nonneg (hW k).le (by positivity)) _
  unfold hlyTerminalHitCoeff hlyTerminalRootBirthProduct
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (h 0)
    (Finset.prod_nonneg (fun k _ => pow_nonneg (h (k + 1)) _)))

/-- Exact one-fibre comparison on the actual input law. Off the shell
support the left side is zero; on it no edge denominator is zero. -/
theorem hly_fin_terminal_joint_hit_of_literal_input {N d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    {H : ℝ} (hH : 0 < H) (hd : 0 < d) (hDim : H * (d : ℝ) = (N : ℝ))
    (s w : ℕ → ℝ) (p : ℕ) (t : EuclideanSpace ℝ (Fin N))
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    {r : ℝ} (hBudget : hlyFlatWidthBudget w p ≤ r) (hFloor : r ≤ hlyFlatShellFloor s p ^ H)
    (z : Fin ((2 : ℕ) ^ p) → EuclideanSpace ℝ (Fin N))
    (hIn : hlyFinRootWeight s p t z ≠ 0 →
      HLYRootedFBMFiniteInput P X H (fun a => a.elim t z)) :
    ENNReal.ofReal (hlyTerminalHitCoeff d p w) * ENNReal.ofReal (hlyFinRootWeight s p t z) ≤
      P (hlyLiteralFixedSampleHit X t r z) := by
  by_cases hz : hlyFinRootWeight s p t z = 0
  · simp only [hz, ENNReal.ofReal_zero, mul_zero, zero_le]
  · let g : ℝ → ℝ := fun u => (u / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d
    obtain ⟨G, hE, hWg⟩ := hly_fin_terminal_product_packet s w g hPos hStep hW t p z hz
    let site : Option (Fin ((2 : ℕ) ^ p)) → EuclideanSpace ℝ (Fin N) := fun a => a.elim t z
    have hLow : ∀ j, hlyFlatShellFloor s p ≤ hlyRootedEdgeLength site G.parent j := fun j => by
      simpa only [hlyRootedEdgeLength, dist_eq_norm, site] using G.edge_floor j
    have hpaths : ∀ j, ∃ L, HLYRootedEdgePath G.parent (some j) L ∧ (L.map G.width).sum ≤ r := by
      intro j
      obtain ⟨L, hp, hB⟩ := G.paths j
      exact ⟨L, hp, hB.trans hBudget⟩
    have hB := hly_rooted_actual_fbm_hit_probability_lower P X hH hd hDim site G.parent
      (hIn hz) G.width (fun j => (G.width_ok j).1) (hPos (max 1 p)) hFloor
      (fun j => (G.width_ok j).2.trans hBudget) hLow hpaths
    have hEq := hly_terminal_factor_eq (N := N) (d := d) G
    change hlyRootedCriticalFactor N d G.width (hlyRootedEdgeLength site G.parent) =
      (Real.exp (-((((2 : ℕ) ^ p) * d : ℕ) : ℝ) / 6) * hlyTerminalWidthMass g G) *
        hlyTerminalEdgeMass G at hEq
    rw [hE,hWg] at hEq
    change hlyRootedCriticalFactor N d G.width (hlyRootedEdgeLength site G.parent) ≤
      P.real (hlyLiteralFixedSampleHit X t r z) at hB
    rw [hEq] at hB
    have hB' : hlyTerminalHitCoeff d p w * hlyFinRootWeight s p t z ≤
        P.real (hlyLiteralFixedSampleHit X t r z) := hB
    calc
      _ = ENNReal.ofReal (hlyTerminalHitCoeff d p w * hlyFinRootWeight s p t z) :=
        (ENNReal.ofReal_mul (hly_terminal_hit_coeff_nonneg d p w hW)).symm
      _ ≤ ENNReal.ofReal (P.real (hlyLiteralFixedSampleHit X t r z)) :=
        ENNReal.ofReal_le_ofReal hB'
      _ = _ := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Literal conditional composition. The supplied actual single joint
law is required ONLY on nonzero shell vectors. It is not implemented
by a claimed adapter from the previously archived coordinate-product
definition, and this theorem does not supply that adapter. -/
theorem hly_literal_anchored_lower_moment_of_joint_input {N d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    [Nontrivial (EuclideanSpace ℝ (Fin N))]
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (Function.uncurry X))
    {H : ℝ} (hH : 0 < H) (hd : 0 < d) (hDim : H * (d : ℝ) = (N : ℝ))
    (s w : ℕ → ℝ) (p : ℕ) (t : EuclideanSpace ℝ (Fin N))
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    {r R : ℝ} (hBudget : hlyFlatWidthBudget w p ≤ r) (hFloor : r ≤ hlyFlatShellFloor s p ^ H)
    (hCut : (15 / 28 : ℝ) * s 0 < R)
    (hIn : ∀ z : Fin ((2 : ℕ) ^ p) → EuclideanSpace ℝ (Fin N), hlyFinRootWeight s p t z ≠ 0 →
      HLYRootedFBMFiniteInput P X H (fun a => a.elim t z)) :
    ENNReal.ofReal (hlyTerminalHitCoeff d p w *
      (hlyAddressRadialCost μ s 0 * (∏ k ∈ Finset.range p, (((2 : ℕ) ^ k).factorial : ℝ) *
        hlyAddressRadialCost μ s k ^ ((2 : ℕ) ^ k)))) ≤
      ∫⁻ ω, (hlyLiteralAnchoredOccupation (μ.restrict (Metric.ball t R)) X t r ω) ^ ((2 : ℕ) ^ p) ∂P := by
  let ν := μ.restrict (Metric.ball t R)
  let M := Measure.pi (fun _ : Fin ((2 : ℕ) ^ p) => ν)
  let c := hlyTerminalHitCoeff d p w
  have hm := hly_fin_root_lintegral_open_cutoff μ s hPos hStep p t hCut
  have hInt := hly_literal_anchored_occupation_moment_tonelli
    (I := Fin ((2 : ℕ) ^ p)) P ν X hX t r
  simp only [Fintype.card_fin] at hInt
  rw [hInt, ENNReal.ofReal_mul (hly_terminal_hit_coeff_nonneg d p w hW), ← hm]
  change ENNReal.ofReal c *
      (∫⁻ z : Fin ((2 : ℕ) ^ p) → EuclideanSpace ℝ (Fin N),
        ENNReal.ofReal (hlyFinRootWeight s p t z) ∂M) ≤
    ∫⁻ z, P (hlyLiteralFixedSampleHit X t r z) ∂M
  rw [← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun z => hly_fin_terminal_joint_hit_of_literal_input
    P X hH hd hDim s w p t hPos hStep hW hBudget hFloor z (hIn z)

end CriticalRange
