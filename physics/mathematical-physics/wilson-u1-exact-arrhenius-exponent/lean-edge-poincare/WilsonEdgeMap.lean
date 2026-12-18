import WilsonGauge
import WilsonHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
namespace WilsonUpper
open WilsonTorus MeasureTheory Set
open scoped BigOperators

abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Edge (n : ℕ) := Bool × Vertex n
abbrev independentPlaquette (n : ℕ) := {p : Vertex n // p ≠ (0,0)}
abbrev QuotientCoordinate (n : ℕ) := independentPlaquette n ⊕ Bool

variable {A : Type*} [AddCommGroup A]

def horizontal {n : ℕ} (a : Edge n → A) (x y : Fin (n+1)) := a (false,(x,y))
def vertical {n : ℕ} (a : Edge n → A) (x y : Fin (n+1)) := a (true,(x,y))

def edgeCurl {n : ℕ} (a : Edge n → A) (p : Vertex n) : A :=
  horizontal a p.1 p.2 + vertical a (succFin p.1) p.2 -
    horizontal a p.1 (succFin p.2) - vertical a p.1 p.2

def edgePeriod {n : ℕ} (a : Edge n → A) (i : Bool) : A :=
  if i then ∑ y : Fin (n+1), vertical a 0 y else ∑ x : Fin (n+1), horizontal a x 0

def edgeQuotient {n : ℕ} : (Edge n → A) →+ (QuotientCoordinate n → A) where
  toFun a := fun i => i.elim (fun (p : independentPlaquette n) => edgeCurl a p.val) (edgePeriod a)
  map_zero' := by
    funext i; cases i <;> simp [edgeCurl,edgePeriod,horizontal,vertical,Pi.zero_apply]
  map_add' := by
    intro a b; funext i; cases i with
    | inl p => dsimp [edgeCurl,horizontal,vertical]; abel
    | inr t => cases t <;> simp [edgePeriod,horizontal,vertical,Finset.sum_add_distrib]

def completeCurl {n : ℕ} (q : QuotientCoordinate n → A) (p : Vertex n) : A :=
  if h : p = (0,0) then -(∑ x : independentPlaquette n, q (.inl x))
  else q (.inl ⟨p,h⟩)

theorem completeCurl_total {n : ℕ} (q : QuotientCoordinate n → A) :
    (∑ p : Vertex n, completeCurl q p) = 0 := by
  classical
  have Ho : (0,0) ∈ (Finset.univ : Finset (Vertex n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ Ho, show completeCurl q ((0,0):Vertex n) =
    -(∑ p : independentPlaquette n, q (.inl p)) by simp [completeCurl]]
  have HB : (∑ p ∈ (Finset.univ.erase (0,0) : Finset (Vertex n)), completeCurl q p) =
      ∑ p : independentPlaquette n, q (.inl p) := by
    refine Finset.sum_bij (fun p hp => ⟨p,Finset.ne_of_mem_erase hp⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ H => congrArg Subtype.val H) ?_ ?_
    · intro p _
      exact ⟨p,Finset.mem_erase.mpr ⟨p.2,Finset.mem_univ _⟩,Subtype.ext rfl⟩
    · intro p hp
      simp [completeCurl,Finset.ne_of_mem_erase hp]
  rw [HB,add_neg_cancel]

theorem periodH_extend {n : ℕ} (H : Fin (n+1) → Fin (n+1) → A) :
    periodH (n+1) (extend2 H) = ∑ x : Fin (n+1), H x 0 := by
  unfold periodH partialSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro x _
  simp [extend2,x.isLt,show 0<n+1 by omega]

theorem periodV_extend {n : ℕ} (V : Fin (n+1) → Fin (n+1) → A) :
    periodV (n+1) (extend2 V) = ∑ y : Fin (n+1), V 0 y := by
  unfold periodV partialSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro y _
  simp [extend2,y.isLt,show 0<n+1 by omega]

theorem edgeQuotient_surjective {n : ℕ} (hn : 0<n) :
    Function.Surjective (edgeQuotient (n := n) (A := A)) := by
  intro q
  let B : Fin (n+1) → Fin (n+1) → A := fun x y => completeCurl q (x,y)
  have HB : (∑ y ∈ Finset.range (n+1), ∑ x ∈ Finset.range (n+1),
      extend2 B x y) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    have H : (∑ y : Fin (n+1), ∑ x : Fin (n+1), extend2 B x y) =
        ∑ y : Fin (n+1), ∑ x : Fin (n+1), B x y := by
      simp [extend2,Fin.isLt]
    rw [H,Finset.sum_comm,← Fintype.sum_prod_type]
    exact completeCurl_total q
  obtain ⟨H,V,hC,hH,hV⟩ :=
    finite_torus_lift (by omega : 2≤n+1) B (q (.inr false)) (q (.inr true)) HB
  let a : Edge n → A := fun e => if e.1 then V e.2.1 e.2.2 else H e.2.1 e.2.2
  refine ⟨a,?_⟩
  funext i
  cases i with
  | inl p =>
    change edgeCurl a p = q (.inl p)
    rw [show edgeCurl a p = B p.val.1 p.val.2 by
      simpa [edgeCurl,horizontal,vertical,a] using hC p.val.1 p.val.2]
    change completeCurl q p.val = _
    unfold completeCurl
    rw [dif_neg p.2]
  | inr t =>
    change edgePeriod a t = q (.inr t)
    cases t
    · simpa [edgePeriod,horizontal,a,periodH_extend] using hH
    · simpa [edgePeriod,vertical,a,periodV_extend] using hV
#print axioms edgeQuotient_surjective
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open WilsonTorus MeasureTheory Set
open scoped BigOperators

abbrev CircleAngle := AddCircle (2*Real.pi)

def circleProduct (ι : Type*) [Fintype ι] : Measure (ι → CircleAngle) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

instance circleProduct_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (circleProduct ι) := by
  unfold circleProduct
  infer_instance

instance circleProduct_haar (ι : Type*) [Fintype ι] :
    (circleProduct ι).IsAddHaarMeasure := by
  unfold circleProduct
  infer_instance

theorem edgeQuotient_continuous (n : ℕ) :
    Continuous (edgeQuotient (n := n) (A := CircleAngle)) := by
  apply continuous_pi
  intro i
  cases i with
  | inl p =>
    change Continuous (fun a => edgeCurl a p.val)
    unfold edgeCurl horizontal vertical
    fun_prop
  | inr t =>
    change Continuous (fun a : Edge n → CircleAngle => edgePeriod a t)
    cases t <;>
      unfold edgePeriod horizontal vertical <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem actual_edge_Haar_pushforward (n : ℕ) (hn : 0<n) :
    MeasurePreserving (edgeQuotient (n := n) (A := CircleAngle))
      (circleProduct (Edge n)) (circleProduct (QuotientCoordinate n)) := by
  exact AddMonoidHom.measurePreserving (edgeQuotient_continuous n)
    (edgeQuotient_surjective hn) (by simp)
#print axioms actual_edge_Haar_pushforward
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open WilsonTorus MeasureTheory Set
open scoped BigOperators
variable {A : Type*} [AddCommGroup A]

def successorEquiv (L : ℕ) : Fin L ≃ Fin L :=
  Equiv.ofBijective succFin (Finite.injective_iff_bijective.mp (by
    intro x y h
    have H := congrArg Fin.val h
    simp only [succFin,succ] at H
    apply Fin.ext
    split at H <;> split at H <;> omega))

theorem sum_edgeCurl_zero {n : ℕ} (a : Edge n → A) :
    (∑ p : Vertex n, edgeCurl a p) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [edgeCurl, Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hV (y : Fin (n+1)) : (∑ x : Fin (n+1), vertical a (succFin x) y) =
      ∑ x : Fin (n+1), vertical a x y :=
    (successorEquiv (n+1)).sum_comp (fun x => vertical a x y)
  have hH (x : Fin (n+1)) : (∑ y : Fin (n+1), horizontal a x (succFin y)) =
      ∑ y : Fin (n+1), horizontal a x y :=
    (successorEquiv (n+1)).sum_comp (fun y => horizontal a x y)
  rw [Finset.sum_comm (f := fun x y => vertical a (succFin x) y)]
  simp_rw [hV,hH]
  rw [Finset.sum_comm (f := fun y x => vertical a x y)]
  abel

theorem omitted_edgeCurl {n : ℕ} (a : Edge n → A) :
    edgeCurl a (0,0) = -∑ p : independentPlaquette n, edgeQuotient a (.inl p) := by
  classical
  have H := sum_edgeCurl_zero a
  have Ho : (0,0) ∈ (Finset.univ : Finset (Vertex n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ Ho] at H
  have HB : (∑ p ∈ (Finset.univ.erase (0,0) : Finset (Vertex n)), edgeCurl a p) =
      ∑ p : independentPlaquette n, edgeQuotient a (.inl p) := by
    refine Finset.sum_bij (fun p hp => ⟨p,Finset.ne_of_mem_erase hp⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ HH => congrArg Subtype.val HH) ?_ ?_
    · intro p _
      exact ⟨p,Finset.mem_erase.mpr ⟨p.2,Finset.mem_univ _⟩,Subtype.ext rfl⟩
    · intros; rfl
  rw [HB] at H
  exact eq_neg_of_add_eq_zero_right H

#print axioms omitted_edgeCurl
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open WilsonTorus MeasureTheory Set
open scoped BigOperators ENNReal

def circleCos : CircleAngle → ℝ := Real.cos_periodic.lift

theorem circleCos_coe (x : ℝ) : circleCos (x : CircleAngle) = Real.cos x :=
  Real.cos_periodic.lift_coe x

theorem circleCos_cont : Continuous circleCos := by
  apply continuous_coinduced_dom.mpr
  simpa only [Function.comp_def,circleCos_coe] using Real.continuous_cos

def realEdgeWeight (n : ℕ) (β : ℝ) (a : Edge n → CircleAngle) : NNReal :=
  (Real.exp (β * ∑ p : Vertex n, circleCos (edgeCurl a p))).toNNReal

def torusQuotientWeight (n : ℕ) (β : ℝ) (q : QuotientCoordinate n → CircleAngle) : NNReal :=
  (Real.exp (β * ((∑ p : independentPlaquette n, circleCos (q (.inl p))) +
    circleCos (-∑ p : independentPlaquette n, q (.inl p))))).toNNReal

theorem torusQuotientWeight_measurable (n : ℕ) (β : ℝ) :
    Measurable (torusQuotientWeight n β) := by
  apply measurable_real_toNNReal.comp
  apply Continuous.measurable
  have hc := circleCos_cont
  fun_prop

theorem actual_edge_weight_factor (n : ℕ) (β : ℝ) :
    realEdgeWeight n β = torusQuotientWeight n β ∘ edgeQuotient := by
  classical
  funext a
  have Ho : (0,0) ∈ (Finset.univ : Finset (Vertex n)) := Finset.mem_univ _
  have HS : (∑ p ∈ (Finset.univ.erase (0,0) : Finset (Vertex n)), circleCos (edgeCurl a p)) =
      ∑ p : independentPlaquette n, circleCos (edgeQuotient a (.inl p)) := by
    refine Finset.sum_bij (fun p hp => ⟨p,Finset.ne_of_mem_erase hp⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ HH => congrArg Subtype.val HH) ?_ ?_
    · intro p _
      exact ⟨p,Finset.mem_erase.mpr ⟨p.2,Finset.mem_univ _⟩,Subtype.ext rfl⟩
    · intros
      rfl
  unfold realEdgeWeight torusQuotientWeight
  simp only [Function.comp_apply]
  rw [← Finset.sum_erase_add _ _ Ho,HS,omitted_edgeCurl]

theorem tilted_measure_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} (h : MeasurePreserving F μ ν)
    {w : Y → NNReal} (hw : Measurable w) :
    MeasurePreserving F (tiltedLaw μ (w ∘ F)) (tiltedLaw ν w) := by
  have hZ : tiltZ μ (w ∘ F) = tiltZ ν w := by
    unfold tiltZ
    simp only [Function.comp_apply]
    have H := integral_map h.aemeasurable
      ((measurable_coe_nnreal_real.comp hw).aestronglyMeasurable (μ := μ.map F))
    rw [h.map_eq] at H
    exact H.symm
  refine ⟨h.measurable,?_⟩
  unfold tiltedLaw
  rw [hZ,Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs]
  let W := fun y => (w y : ℝ≥0∞)
  have hW : Measurable W := measurable_coe_nnreal_ennreal.comp hw
  have hId : (s.indicator W) ∘ F = (F ⁻¹' s).indicator (W ∘ F) := by
    funext x
    by_cases hh : F x ∈ s <;> simp [Function.comp_def,hh]
  rw [← lintegral_indicator (h.measurable hs),← lintegral_indicator hs]
  change (∫⁻ x, (F ⁻¹' s).indicator (W ∘ F) x ∂μ) = ∫⁻ y, s.indicator W y ∂ν
  rw [← hId]
  simp only [Function.comp_apply]
  rw [← lintegral_map (hW.indicator hs) h.measurable, h.map_eq]

/-- Normalized original Wilson edge Gibbs law with product edge Haar. -/
def actualWilsonEdgeLaw (n : ℕ) (β : ℝ) : Measure (Edge n → CircleAngle) :=
  tiltedLaw (circleProduct (Edge n)) (realEdgeWeight n β)

/-- Exact expected pushforward of the original edge Gibbs, before replacing the
compact quotient coordinates by their real representatives. -/
theorem actual_Wilson_edge_pushforward (n : ℕ) (hn : 0<n) (β : ℝ) :
    MeasurePreserving (edgeQuotient (n := n) (A := CircleAngle)) (actualWilsonEdgeLaw n β)
      (tiltedLaw (circleProduct (QuotientCoordinate n)) (torusQuotientWeight n β)) := by
  unfold actualWilsonEdgeLaw
  rw [actual_edge_weight_factor]
  exact tilted_measure_preserving (actual_edge_Haar_pushforward n hn)
    (torusQuotientWeight_measurable n β)

#print axioms actual_Wilson_edge_pushforward
end WilsonUpper
end
