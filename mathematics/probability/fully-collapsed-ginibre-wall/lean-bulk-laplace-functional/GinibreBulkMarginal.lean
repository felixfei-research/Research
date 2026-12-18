import GinibreBulkActualProjection
import GinibreBulkFredholm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Filter Set Matrix
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

theorem bulkCorrDet_measurable {X : Type*} [MeasurableSpace X] {K : X → X → ℂ}
    (hm : Measurable (fun p : X × X => K p.1 p.2)) (k : ℕ) :
    Measurable (bulkCorrDet K k) := by
  unfold bulkCorrDet
  simp only [Matrix.det_apply',Matrix.of_apply]
  apply Finset.measurable_sum
  intro σ _
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro i _
  have hσ : Measurable (fun f : Fin k → X => f (σ i)) := measurable_pi_apply (σ i)
  have hi : Measurable (fun f : Fin k → X => f i) := measurable_pi_apply i
  intro S hS
  exact (hσ.prodMk hi) (hm hS)

lemma bulkPhysicalK_measurable (n : ℕ) (y₀ a : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => bulkPhysicalK n y₀ a p.1 p.2) :=
  (bulkFiniteKernel_continuous n y₀ a).measurable

instance : SigmaFinite bulkHalfPlane := by unfold bulkHalfPlane; infer_instance

def bulkPhysicalMu (k : ℕ) : Measure (Fin k → ℝ × ℝ) :=
  Measure.pi (fun _ => bulkHalfPlane)

instance (k : ℕ) : SigmaFinite (bulkPhysicalMu k) := by unfold bulkPhysicalMu; infer_instance

lemma bulkCorrDet_ae_product_bound (n k : ℕ) (y₀ a : ℝ) (x : Fin k → ℝ × ℝ) :
    ‖bulkCorrDet (bulkPhysicalK n y₀ a) k x‖ ≤
      ∏ i, (bulkPhysicalK n y₀ a (x i) (x i)).re := by
  let z := fun i : Fin k => bulkWeightedEval n y₀ a (x i).1 (x i).2
  let Q := bulkKernelPairing n y₀ a
  have he : Matrix.of (fun i j => bulkPhysicalK n y₀ a (x i) (x j)) = Q.gram z := by
    ext i j
    exact bulkKernelFinite_pairing _ _ _ _ _ _ _
  unfold bulkCorrDet
  rw [he]
  have hval (i : Fin k) : bulkPhysicalK n y₀ a (x i) (x i) = Q.pair (z i) (z i) :=
    bulkKernelFinite_pairing _ _ _ _ _ _ _
  simp_rw [hval]
  exact bulkGramHadamard Q k z

lemma bulkCorrDet_integrable (n k : ℕ) (y₀ a : ℝ) (h : (Fin k → ℝ × ℝ) → ℂ)
    (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    Integrable (fun x => h x*bulkCorrDet (bulkPhysicalK n y₀ a) k x) (bulkPhysicalMu k) := by
  have hI : Integrable (fun t : ℝ × ℝ => (bulkPhysicalK n y₀ a t t).re) bulkHalfPlane :=
    (bulk_actual_kernel_projection n y₀ a).1.re
  apply (Integrable.fintype_prod (fun _ : Fin k => hI)).mono'
    ((hm.mul (bulkCorrDet_measurable (bulkPhysicalK_measurable n y₀ a) k)).aestronglyMeasurable)
  filter_upwards [] with x
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact bulkCorrDet_ae_product_bound n k y₀ a x

theorem bulkCorrDet_above_rank (n k : ℕ) (y₀ a : ℝ) (hk : n+1 < k) (x : Fin k → ℝ × ℝ) :
    bulkCorrDet (bulkPhysicalK n y₀ a) k x = 0 := by
  let W := wallGramExp (n+1) (bulkN n) a
  let F : Matrix (Fin k) (Fin (n+1)) ℂ := fun i j => bulkOfficialPhi n y₀ a (x i).1 (x i).2 j
  let G : Matrix (Fin (n+1)) (Fin k) ℂ := fun i j => star (F j i)
  have he : Matrix.of (fun i j => bulkPhysicalK n y₀ a (x i) (x j)) = (F*W⁻¹)*G := by
    ext i j
    change bulkKernelFinite n y₀ a (x i).1 (x i).2 (x j).1 (x j).2 = _
    rw [bulk_actual_official_kernel,Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rfl
  unfold bulkCorrDet
  rw [he]
  by_contra h
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hr := (Matrix.rank_mul_le_left (F*W⁻¹) G).trans (Matrix.rank_le_card_width _)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin, Fintype.card_fin] at hr
  omega

def bulkTailWeight (l k : ℕ) (h : ℝ × ℝ → ℂ)
    (x : Fin (l+k) → ℝ × ℝ) : ℂ :=
  ∏ i : Fin k, h (x (Fin.natAdd l i))

lemma bulkTailWeight_measurable (l k : ℕ) {h : ℝ × ℝ → ℂ} (hm : Measurable h) :
    Measurable (bulkTailWeight l k h) := by
  unfold bulkTailWeight
  exact Finset.measurable_prod _ (fun i _ => hm.comp (measurable_pi_apply (Fin.natAdd l i)))

lemma bulkTailWeight_norm (l k : ℕ) {h : ℝ × ℝ → ℂ} (hb : ∀ x, ‖h x‖ ≤ 1)
    (x : Fin (l+k) → ℝ × ℝ) : ‖bulkTailWeight l k h x‖ ≤ 1 := by
  unfold bulkTailWeight
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hb _)

def bulkPartialWeightedMoment (n l k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x : Fin (l+k) → ℝ × ℝ, bulkTailWeight l k h x * bulkCorrDet (bulkPhysicalK n y₀ a) (l+k) x
    ∂bulkPhysicalMu (l+k)

lemma bulkPhysicalMu_head_split (m : ℕ) :
    MeasurePreserving ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ × ℝ) 0).symm)
      (bulkHalfPlane.prod (bulkPhysicalMu m)) (bulkPhysicalMu (m+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => bulkHalfPlane) 0).symm

lemma bulkPhysicalMu_head_split_apply (m : ℕ) (t : ℝ × ℝ) (z : Fin m → ℝ × ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ × ℝ) 0).symm (t,z) = bulkCons t z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,bulkCons]

lemma bulkPartialWeightedMoment_succ (n l k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (hm : Measurable h) (hb : ∀ t, ‖h t‖ ≤ 1) :
    bulkPartialWeightedMoment n (l+1) k y₀ a h =
      (((n+1:ℕ):ℂ)-(l+k:ℕ))*bulkPartialWeightedMoment n l k y₀ a h := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((l+k)+1) => ℝ × ℝ) 0).symm
  have hnat : l+1+k = l+k+1 := by omega
  let F := fun x : Fin (l+k+1) → ℝ × ℝ =>
    bulkTailWeight (l+1) k h (x ∘ Fin.cast hnat) * bulkCorrDet (bulkPhysicalK n y₀ a) (l+k+1) x
  have hnat' : l + 1 + k = l + k + 1 := hnat
  have hF : Integrable F (bulkPhysicalMu (l+k+1)) := by
    apply bulkCorrDet_integrable n (l+k+1) y₀ a
    · exact (bulkTailWeight_measurable (l+1) k hm).comp
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    · intro x; exact bulkTailWeight_norm (l+1) k hb _
  have hcast : (∫ x, F x ∂bulkPhysicalMu (l+k+1)) =
      bulkPartialWeightedMoment n (l+1) k y₀ a h := by
    let E := finCongr hnat
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (l+k+1) => bulkHalfPlane) E
    change MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (l+k+1) => ℝ × ℝ) E)
      (bulkPhysicalMu (l+1+k)) (bulkPhysicalMu (l+k+1)) at hmp
    rw [← hmp.integral_comp' F]
    apply integral_congr_ae
    filter_upwards [] with x
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (l+k+1) => ℝ × ℝ) E x
    have hΦ (i : Fin (l+1+k)) : Φ (E i) = x i := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) E x i
    change F Φ = _
    unfold F
    have hmap : Φ ∘ Fin.cast hnat = x := funext hΦ
    rw [hmap]
    congr 1
    unfold bulkCorrDet
    rw [← Matrix.det_submatrix_equiv_self E (Matrix.of (fun i j =>
      bulkPhysicalK n y₀ a (Φ i) (Φ j)))]
    congr 1
    all_goals ext i j <;> simp [hΦ]
  rw [← hcast,← (bulkPhysicalMu_head_split (l+k)).integral_comp']
  change (∫ z, F (e z) ∂bulkHalfPlane.prod (bulkPhysicalMu (l+k))) = _
  have hFE : Integrable (fun z => F (e z)) (bulkHalfPlane.prod (bulkPhysicalMu (l+k))) :=
    (bulkPhysicalMu_head_split (l+k)).integrable_comp_of_integrable hF
  rw [integral_prod_symm _ hFE]
  have hfun (x : Fin (l+k) → ℝ × ℝ) (t : ℝ × ℝ) :
      F (e (t,x)) = bulkTailWeight l k h x * bulkCorrDet (bulkPhysicalK n y₀ a) (l+k+1) (bulkCons t x) := by
    unfold e F
    rw [bulkPhysicalMu_head_split_apply]
    congr 1
    unfold bulkTailWeight
    apply Finset.prod_congr rfl
    intro i _
    change h (bulkCons t x (Fin.cast hnat (Fin.natAdd (l+1) i))) = _
    have he : Fin.cast hnat (Fin.natAdd (l+1) i) = (Fin.natAdd l i).succ := by
      apply Fin.ext
      simp <;> omega
    rw [he,bulkCons_succ]
  simp_rw [hfun,integral_const_mul,bulk_actual_correlation_contraction]
  unfold bulkPartialWeightedMoment
  rw [← integral_const_mul]
  congr 1
  ext z
  ring

#print axioms bulkPartialWeightedMoment_succ
end
end GinibreWall
