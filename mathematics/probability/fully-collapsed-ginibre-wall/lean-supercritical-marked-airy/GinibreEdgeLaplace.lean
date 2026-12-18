import GinibreEdgeFredholm

open MeasureTheory Filter Set Real Complex Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def edgePlainWeightedMoment (n k : ℕ) (a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
    ∫ x : Fin k → ℝ × ℝ, (∏ i, h (x i))*bulkCorrDet (edgePhysicalK n a) k x
      ∂bulkPhysicalMu k

lemma edge_series_support_restrict (n k : ℕ) (a : ℝ) (h : ℝ × ℝ → ℂ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, h x = 0) :
    edgePlainWeightedMoment n k a h =
      ∫ x : Fin k → ℝ × ℝ, (∏ i, h (x i))*bulkCorrDet (edgePhysicalK n a) k x
        ∂(Measure.pi (fun _ => bulkHalfPlane.restrict S)) := by
  let T := Set.univ.pi (fun _ : Fin k => S)
  let F := fun x : Fin k → ℝ × ℝ => (∏ i,h (x i))*bulkCorrDet (edgePhysicalK n a) k x
  have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => hS)
  have hr : (bulkPhysicalMu k).restrict T = Measure.pi (fun _ : Fin k => bulkHalfPlane.restrict S) :=
    Measure.restrict_pi_pi (fun _ : Fin k => bulkHalfPlane) (fun _ => S)
  unfold edgePlainWeightedMoment
  rw [← hr,← integral_indicator hT]
  apply integral_congr_ae
  filter_upwards [] with x
  change F x = T.indicator F x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hz : ∃ i : Fin k, x i ∉ S := by
      by_contra h
      push_neg at h
      exact hx (fun i _ => h i)
    obtain ⟨i,hi⟩ := hz
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hsupp _ hi),zero_mul]

theorem edge_actual_compact_Laplace (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K)
    (a L : ℝ) (ha : √2 < a) (V : Set ℝ) (hV : IsCompact V)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L ∧ x.2 ∈ V) (hsupp : ∀ x ∉ S, h x = 0) :
    Tendsto (fun n => edgeOfficialLaplace n a h) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) h
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2))) := by
  let μ := bulkHalfPlane.restrict S
  letI : IsFiniteMeasure μ := ⟨by simpa [μ,hS] using hfin⟩
  have hμ : ∀ᵐ x ∂μ, |x.1| ≤ L ∧ x.2 ∈ V := (ae_restrict_mem hS).mono hcoord
  have h1 (n : ℕ) : edgeOfficialLaplace n a h = bulkFredholmSeries μ h (edgePhysicalK n a) := by
    rw [edge_actual_Fredholm_finite n a ha h hm hb]
    unfold bulkFredholmSeries
    congr 1
    funext k
    unfold bulkFredholmTerm μ
    exact congrArg ((k.factorial : ℂ)⁻¹ * ·) (edge_series_support_restrict n k a h S hS hsupp)
  simp_rw [h1]
  exact edge_actual_Fredholm_series μ h hm hb P K H L a V hV hμ ha

def edgeActualMicroscopicLaplace (n : ℕ) (a : ℝ) (f : ℝ × ℝ → ℝ) : ℂ :=
  (∫ z : Fin (n+1) → ℂ,
    (Real.exp (-∑ i, f (bulkN n*((z i).re-a),edgeDen n*((z i).im-Real.sqrt 2))):ℂ) *
      ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a) /
    (∫ z : Fin (n+1) → ℂ, ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a)

lemma edge_actual_physical_coordinates (n : ℕ) (a : ℝ) (z : ℂ) :
    edgeChartEquiv n ((bulkCoordinateEquiv n (Real.sqrt 2) a).symm z) =
      (bulkN n*(z.re-a),edgeDen n*(z.im-Real.sqrt 2)) := by
  rw [bulk_actual_physical_coordinates]
  apply Prod.ext
  · rfl
  · change (edgeScale n)⁻¹ * (bulkN n*(z.im-√2)) = _
    unfold edgeScale
    field_simp [(bulkN_pos n).ne',(edgeDen_pos n).ne']

def edgeAiryReference (Ai : ℝ → ℝ) (v w : ℝ) : ℂ :=
  ((Real.sqrt 2 * ∫ r in Ioi 0, Ai (Real.sqrt 2*v + r) * Ai (Real.sqrt 2*w + r) : ℝ):ℂ)

/-- Supercritical compact Laplace functionals at the upper tangential edge, given the
classical *unmarked* GUE Hermite edge data for the Airy kernel with the displayed scaling. -/
theorem edge_actual_ginibre_marked_Airy_compact_Laplace (P : BulkEnd) (Ai : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (a L : ℝ) (ha : √2 < a) (V : Set ℝ) (hV : IsCompact V)
    (f : ℝ × ℝ → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L ∧ x.2 ∈ V) (hsupp : ∀ x ∉ S, f x = 0) :
    Tendsto (fun n => edgeActualMicroscopicLaplace n a f) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) (bulkPhysicalLaplaceWeight f)
        (fun x y => edgeMarkedKernel (edgeAiryReference Ai) a x.1 x.2 y.1 y.2))) := by
  have hme : Measurable (bulkPhysicalLaplaceWeight f) := by unfold bulkPhysicalLaplaceWeight; fun_prop
  have hnorm (x : ℝ × ℝ) : ‖bulkPhysicalLaplaceWeight f x‖ ≤ 1 := by
    unfold bulkPhysicalLaplaceWeight
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (hpos x))))]
    linarith [Real.exp_pos (-f x)]
  have hs (x : ℝ × ℝ) (hx : x ∉ S) : bulkPhysicalLaplaceWeight f x = 0 := by
    simp [bulkPhysicalLaplaceWeight,hsupp x hx]
  have h := edge_actual_compact_Laplace P (edgeAiryReference Ai) H a L ha V hV _ hme hnorm S hS hfin hcoord hs
  have he (n : ℕ) : edgeOfficialLaplace n a (bulkPhysicalLaplaceWeight f) =
      edgeActualMicroscopicLaplace n a f := by
    unfold edgeOfficialLaplace bulkOfficialConditionedLaPlace edgeActualMicroscopicLaplace
    simp_rw [Function.comp_def,edge_actual_physical_coordinates]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,← add_sub_assoc,add_sub_cancel_left]
    rw [← Complex.ofReal_prod,← Real.exp_sum, Finset.sum_neg_distrib]
  simpa only [he] using h

#print axioms edge_actual_ginibre_marked_Airy_compact_Laplace
end
end GinibreWall
