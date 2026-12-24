import CriticalRange.HLYFiniteCorrelatedGaussianSoftBox
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pointwise rooted witness for the original field. The sample law is
taken at the literal sites of X. The root is one of the sampled sites, not
an extra integrated vertex or an extra factor in the probability bound. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {N d : ℕ}

/-- 'none' is the fixed anchor, and 'some v' is the v-th actual site. -/
def hlyRootedFBMSites (t : EuclideanSpace ℝ (Fin N))
    (z : V → EuclideanSpace ℝ (Fin N)) : Option V → EuclideanSpace ℝ (Fin N)
  | none => t
  | some v => t + z v

def hlyRootedPointArray
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (site : Option V → EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    (Option V × Fin d) → ℝ :=
  fun q => (X ω (site q.1)) q.2

def hlyRootedIsotropicCovariance (H : ℝ) (s t : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (‖s‖ ^ (2 * H) + ‖t‖ ^ (2 * H) - ‖s - t‖ ^ (2 * H)) / 2

/-- Exact ingress: one original joint point law and its true same-coordinate
covariance and means. Cross-coordinate/edge independence is not a field. -/
structure HLYRootedFBMFiniteInput (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (H : ℝ) (site : Option V → EuclideanSpace ℝ (Fin N)) : Prop where
  sample_ae : AEMeasurable (hlyRootedPointArray X site) P
  sample_gaussian : IsGaussian (P.map (hlyRootedPointArray X site))
  centered : ∀ q : Option V × Fin d, (∫ ω, hlyRootedPointArray X site ω q ∂P) = 0
  same_coordinate_covariance : ∀ i j : Option V, ∀ a : Fin d,
    covariance (fun ω => hlyRootedPointArray X site ω (i, a))
      (fun ω => hlyRootedPointArray X site ω (j, a)) P =
      hlyRootedIsotropicCovariance H (site i) (site j)

/-- It sends the *one* joint vector to all the head-minus-parent increments. -/
def hlyRootedEdgeMap (d : ℕ) (parent : V → Option V) :
    ((Option V × Fin d) → ℝ) →L[ℝ] ((V × Fin d) → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    (ContinuousLinearMap.proj (some q.1, q.2) : ((Option V × Fin d) → ℝ) →L[ℝ] ℝ) -
    ContinuousLinearMap.proj (parent q.1, q.2)

theorem hly_rooted_edge_map_apply (parent : V → Option V)
    (x : (Option V × Fin d) → ℝ) (q : V × Fin d) :
    hlyRootedEdgeMap d parent x q = x (some q.1, q.2) - x (parent q.1, q.2) := rfl

def hlyRootedEdgeLength (site : Option V → EuclideanSpace ℝ (Fin N))
    (parent : V → Option V) (v : V) : ℝ :=
  ‖site (some v) - site (parent v)‖

theorem hly_rooted_edge_length_anchored
    (t : EuclideanSpace ℝ (Fin N)) (z : V → EuclideanSpace ℝ (Fin N))
    (parent : V → Option V) (v : V) :
    hlyRootedEdgeLength (hlyRootedFBMSites t z) parent v =
      ‖z v - (parent v).elim 0 z‖ := by
  cases h : parent v with
  | none =>
    rw [hlyRootedEdgeLength, h]
    change ‖t + z v - t‖ = ‖z v - 0‖
    congr 1 <;> abel
  | some p =>
    rw [hlyRootedEdgeLength, h]
    change ‖t + z v - (t + z p)‖ = ‖z v - z p‖
    congr 1 <;> abel

def hlyRootedEdgeLaw (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (site : Option V → EuclideanSpace ℝ (Fin N)) (parent : V → Option V) :
    Measure ((V × Fin d) → ℝ) :=
  (P.map (hlyRootedPointArray X site)).map (hlyRootedEdgeMap d parent)

def hlyRootedEdgeWidth (d : ℕ) (δ : V → ℝ) (q : V × Fin d) : ℝ :=
  δ q.1 / Real.sqrt (d : ℝ)

def hlyRootedEdgeSigma (d : ℕ) (H : ℝ) (ℓ : V → ℝ) (q : V × Fin d) : ℝ :=
  (ℓ q.1) ^ H

/-- Actual pushforward is centered Gaussian. Its diagonal is the scalar
increment variogram, obtained from the original pair covariance. -/
theorem hly_rooted_actual_edge_gaussian
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    {H : ℝ} (hH : 0 < H) (site : Option V → EuclideanSpace ℝ (Fin N))
    (parent : V → Option V) (hin : HLYRootedFBMFiniteInput P X H site) :
    IsGaussian (hlyRootedEdgeLaw P X site parent) ∧
    (∀ q : V × Fin d, (∫ y : (V × Fin d) → ℝ, y q ∂(hlyRootedEdgeLaw P X site parent)) = 0) ∧
    (∀ q : V × Fin d,
      variance (fun y : (V × Fin d) → ℝ => y q) (hlyRootedEdgeLaw P X site parent) =
        (hlyRootedEdgeSigma d H (hlyRootedEdgeLength site parent) q) ^ 2) := by
  let A := hlyRootedPointArray X site
  let μ := P.map A
  let E := hlyRootedEdgeMap d parent
  letI : IsGaussian μ := hin.sample_gaussian
  have hE : Measurable E := E.continuous.measurable
  have hX : AEMeasurable A P := hin.sample_ae
  have hcoord (q : Option V × Fin d) :
      Continuous (fun x : (Option V × Fin d) → ℝ => x q) := continuous_apply q
  have hm (q : Option V × Fin d) :
      (∫ x : (Option V × Fin d) → ℝ, x q ∂μ) = 0 := by
    change (∫ x : (Option V × Fin d) → ℝ, x q ∂(P.map A)) = 0
    rw [integral_map hX (hcoord q).aestronglyMeasurable]
    exact hin.centered q
  have hC (i j : Option V) (a : Fin d) :
      covariance (fun x : (Option V × Fin d) → ℝ => x (i, a))
        (fun x => x (j, a)) μ = hlyRootedIsotropicCovariance H (site i) (site j) := by
    change covariance (fun x : (Option V × Fin d) → ℝ => x (i, a))
      (fun x => x (j, a)) (P.map A) = _
    rw [covariance_map_fun (hcoord (i, a)).aestronglyMeasurable
      (hcoord (j, a)).aestronglyMeasurable hX]
    exact hin.same_coordinate_covariance i j a
  have hLip (q : Option V × Fin d) :
      MemLp (fun x : (Option V × Fin d) → ℝ => x q) 2 μ :=
    IsGaussian.memLp_dual μ
      (ContinuousLinearMap.proj q : ((Option V × Fin d) → ℝ) →L[ℝ] ℝ) 2 (by simp)
  have hInt (q : Option V × Fin d) :
      Integrable (fun x : (Option V × Fin d) → ℝ => x q) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.proj q)
  have h2H : (2 * H) ≠ 0 := mul_ne_zero two_ne_zero hH.ne'
  have hdiag (i : Option V) (a : Fin d) :
      variance (fun x : (Option V × Fin d) → ℝ => x (i, a)) μ = ‖site i‖ ^ (2 * H) := by
    rw [← covariance_self (hcoord (i, a)).measurable.aemeasurable, hC i i a,
      hlyRootedIsotropicCovariance, sub_self, norm_zero, Real.zero_rpow h2H]
    ring
  refine ⟨ProbabilityTheory.isGaussian_map (μ := μ) E, ?_, ?_⟩
  · intro q
    change (∫ y : (V × Fin d) → ℝ, y q ∂(μ.map E)) = 0
    rw [integral_map hE.aemeasurable (continuous_apply q).aestronglyMeasurable]
    change (∫ x : (Option V × Fin d) → ℝ,
      x (some q.1, q.2) - x (parent q.1, q.2) ∂μ) = 0
    rw [integral_sub (hInt _) (hInt _), hm, hm, sub_self]
  · intro q
    change variance (fun y : (V × Fin d) → ℝ => y q) (μ.map E) =
      (hlyRootedEdgeSigma d H (hlyRootedEdgeLength site parent) q) ^ 2
    rw [variance_map (continuous_apply q).measurable.aemeasurable hE.aemeasurable]
    change variance (fun x : (Option V × Fin d) → ℝ =>
      x (some q.1, q.2) - x (parent q.1, q.2)) μ =
        (hlyRootedEdgeSigma d H (hlyRootedEdgeLength site parent) q) ^ 2
    calc
      _ = ‖site (some q.1) - site (parent q.1)‖ ^ (2 * H) := by
        rw [variance_fun_sub (hLip (some q.1, q.2)) (hLip (parent q.1, q.2)),
          hdiag (some q.1) q.2, hdiag (parent q.1) q.2, hC (some q.1) (parent q.1) q.2,
          hlyRootedIsotropicCovariance]
        ring
      _ = _ := by
        change ‖site (some q.1) - site (parent q.1)‖ ^ (2 * H) =
          (‖site (some q.1) - site (parent q.1)‖ ^ H) ^ (2 : ℕ)
        rw [← Real.rpow_mul_natCast (norm_nonneg _) H 2]
        congr 1 <;> ring

/-- Deterministic floor for the Gaussian width gate. -/
theorem hly_rooted_width_le_sigma (hd : 0 < d)
    {H s r : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (hr : r ≤ s ^ H)
    (δ ℓ : V → ℝ) (hδ₀ : ∀ e, 0 < δ e) (hδr : ∀ e, δ e ≤ r) (hℓ : ∀ e, s ≤ ℓ e)
    (q : V × Fin d) :
    0 < hlyRootedEdgeWidth d δ q ∧
      hlyRootedEdgeWidth d δ q ≤ hlyRootedEdgeSigma d H ℓ q := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hS₁ : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hd₁)
  have hS : 0 < Real.sqrt (d : ℝ) := zero_lt_one.trans_le hS₁
  refine ⟨div_pos (hδ₀ q.1) hS, ?_⟩
  change δ q.1 / Real.sqrt (d : ℝ) ≤ (ℓ q.1) ^ H
  exact (div_le_self (hδ₀ q.1).le hS₁).trans
    ((hδr q.1).trans (hr.trans (Real.rpow_le_rpow hs (hℓ q.1) hH.le)))

/-- Radius-r^(1/H) parameter core at any actual center. This is not a
Gaussian mass calculation and is not a shell integral of the singular kernel. -/
theorem hly_rooted_short_edge_volume {H r : ℝ} (hH : 0 < H) (hr : 0 ≤ r)
    (hcrit : H * (d : ℝ) = (N : ℝ)) (t : EuclideanSpace ℝ (Fin N)) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.closedBall t (r ^ H⁻¹)) =
      r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin N))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.addHaar_real_closedBall _ t (Real.rpow_nonneg hr _), finrank_euclideanSpace_fin,
    ← Real.rpow_mul_natCast hr H⁻¹ N]
  have he : H⁻¹ * (N : ℝ) = (d : ℝ) := by
    rw [← hcrit, ← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
  rw [he, Real.rpow_natCast]

/-- The deterministic root path runs from a vertex to its parent and
appends the already certified parent-to-root path. -/
inductive HLYRootedEdgePath (parent : V → Option V) : Option V → List V → Prop where
  | root : HLYRootedEdgePath parent none []
  | link {v : V} {L : List V} :
      HLYRootedEdgePath parent (parent v) L → HLYRootedEdgePath parent (some v) (v :: L)

private theorem hly_rooted_path_distance {E : Type*} [PseudoMetricSpace E]
    (parent : V → Option V) (g : Option V → E) (δ : V → ℝ)
    (hδ : ∀ v, dist (g (some v)) (g (parent v)) ≤ δ v)
    {v : Option V} {L : List V} (hp : HLYRootedEdgePath parent v L) :
    dist (g v) (g none) ≤ (L.map δ).sum := by
  induction hp with
  | root => simp
  | @link v L _ ih =>
    calc
      _ ≤ dist (g (some v)) (g (parent v)) + dist (g (parent v)) (g none) :=
        dist_triangle _ _ _
      _ ≤ δ v + (L.map δ).sum := add_le_add (hδ v) ih
      _ = _ := by simp only [List.map_cons, List.sum_cons]

private theorem hly_rooted_norm_of_coordinate (hd : 0 < d)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d))
    (hcoord : ∀ a, |x a| ≤ δ / Real.sqrt (d : ℝ)) :
    ‖x‖ ≤ δ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hsq : ‖x‖ ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ a : Fin d, ‖x a‖ ^ 2) ≤ ∑ _ : Fin d, (δ / Real.sqrt (d : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [Real.norm_eq_abs] using hcoord a) 2
      _ = δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_pow, Real.sq_sqrt hdR.le]
        field_simp [hdR.ne'] <;> ring
  exact le_of_sq_le_sq hsq hδ

def hlyRootedCriticalFactor (N d : ℕ) (δ ℓ : V → ℝ) : ℝ :=
  Real.exp (-((Fintype.card V * d : ℕ) : ℝ) / 6) *
    ∏ e, (δ e / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d / (ℓ e) ^ N

private theorem hly_rooted_critical_factor_eq (hd : 0 < d) {H : ℝ}
    (hcrit : H * (d : ℝ) = (N : ℝ)) (δ ℓ : V → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    hlySoftFiniteLower (hlyRootedEdgeSigma d H ℓ) (hlyRootedEdgeWidth d δ) =
      hlyRootedCriticalFactor N d δ ℓ := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  simp only [hlySoftFiniteLower, hlyRootedCriticalFactor, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [hlyRootedEdgeSigma, hlyRootedEdgeWidth, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have he : (δ e / Real.sqrt (d : ℝ)) / (4 * Real.pi * (ℓ e) ^ H) =
      (δ e / (4 * Real.pi * Real.sqrt (d : ℝ))) / ((ℓ e) ^ H) := by
    field_simp [Real.pi_ne_zero, hs.ne', (Real.rpow_pos_of_pos (hℓ e) H).ne'] <;> ring
  rw [he, div_pow, ← Real.rpow_mul_natCast (hℓ e).le H d, hcrit, Real.rpow_natCast]

private theorem hly_rooted_physical_box_measurable (w : V × Fin d → ℝ) :
    MeasurableSet (hlySoftFinitePhysicalBox w) := by
  have h : hlySoftFinitePhysicalBox w = univ.pi (fun i => Set.Icc (-(w i)) (w i)) := by
    ext x
    change (∀ i, |x i| ≤ w i) ↔ x ∈ univ.pi (fun i => Set.Icc (-(w i)) (w i))
    constructor
    · intro hx
      exact Set.mem_pi.mpr fun i _ => Set.mem_Icc.mpr (abs_le.mp (hx i))
    · intro hx i
      exact abs_le.mpr (Set.mem_Icc.mp ((Set.mem_pi.mp hx) i (Set.mem_univ i)))
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Entry to the rooted combinatorial integration: at these actual sites,
all anchored vertex evaluations hit the radius-r Euclidean ball with the
explicitly grouped rank-one edge factors. The paths and floor are purely
deterministic inputs. This does not integrate over choices of the sites. -/
theorem hly_rooted_actual_fbm_hit_probability_lower
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    {H : ℝ} (hH : 0 < H) (hd : 0 < d) (hcrit : H * (d : ℝ) = (N : ℝ))
    (site : Option V → EuclideanSpace ℝ (Fin N)) (parent : V → Option V)
    (hin : HLYRootedFBMFiniteInput P X H site) (δ : V → ℝ) (hδ : ∀ e, 0 < δ e)
    {s r : ℝ} (hs : 0 < s) (hfloor : r ≤ s ^ H) (hδr : ∀ e, δ e ≤ r)
    (hℓ : ∀ e, s ≤ hlyRootedEdgeLength site parent e)
    (hPath : ∀ e, ∃ L, HLYRootedEdgePath parent (some e) L ∧ (L.map δ).sum ≤ r) :
    hlyRootedCriticalFactor N d δ (hlyRootedEdgeLength site parent) ≤
      P.real {ω | ∀ v : V, ‖X ω (site (some v)) - X ω (site none)‖ ≤ r} := by
  let A := hlyRootedPointArray X site
  let E := hlyRootedEdgeMap d parent
  let ℓ := hlyRootedEdgeLength site parent
  let w := hlyRootedEdgeWidth d δ
  let σ := hlyRootedEdgeSigma d H ℓ
  let ν := hlyRootedEdgeLaw P X site parent
  let B := hlySoftFinitePhysicalBox w
  have hga := hly_rooted_actual_edge_gaussian P X hH site parent hin
  letI : IsGaussian ν := hga.1
  have hw (q : V × Fin d) : 0 < w q ∧ w q ≤ σ q :=
    hly_rooted_width_le_sigma hd hH hs.le hfloor δ ℓ hδ hδr hℓ q
  have hLow : hlySoftFiniteLower σ w ≤ ν.real B :=
    hly_soft_finite_centered_gaussian_physical_box_lower ν hga.2.1 σ w
      (fun q => (hw q).1) (fun q => (hw q).2) hga.2.2
  have hBm : MeasurableSet B := hly_rooted_physical_box_measurable w
  have hEm : Measurable E := E.continuous.measurable
  have hMap : ν.real B = P.real (A ⁻¹' (E ⁻¹' B)) := by
    have hPre : MeasurableSet (E ⁻¹' B) := hEm hBm
    have hPush : (P.map A) (E ⁻¹' B) = P (A ⁻¹' (E ⁻¹' B)) :=
      Measure.map_apply_of_aemeasurable (μ := P) (f := A) hin.sample_ae hPre
    change ((P.map A).map E).real B = _
    simp only [measureReal_def, Measure.map_apply hEm hBm]
    exact congrArg ENNReal.toReal hPush
  have hSubset : A ⁻¹' (E ⁻¹' B) ⊆
      {ω | ∀ v : V, ‖X ω (site (some v)) - X ω (site none)‖ ≤ r} := by
    intro ω hω v
    have hbox : ∀ q : V × Fin d, |E (A ω) q| ≤ w q := hω
    let g : Option V → EuclideanSpace ℝ (Fin d) := fun q => X ω (site q)
    have hb (e : V) : dist (g (some e)) (g (parent e)) ≤ δ e := by
      rw [dist_eq_norm]
      apply hly_rooted_norm_of_coordinate hd (hδ e).le
      intro a
      exact hbox (e, a)
    obtain ⟨L, hP, hL⟩ := hPath v
    have hv := (hly_rooted_path_distance parent g δ hb hP).trans hL
    rw [dist_eq_norm] at hv
    exact hv
  calc
    hlyRootedCriticalFactor N d δ ℓ = hlySoftFiniteLower σ w :=
      (hly_rooted_critical_factor_eq hd hcrit δ ℓ (fun e => hs.trans_le (hℓ e))).symm
    _ ≤ ν.real B := hLow
    _ = P.real (A ⁻¹' (E ⁻¹' B)) := hMap
    _ ≤ _ := measureReal_mono hSubset (measure_ne_top P _)

end CriticalRange
