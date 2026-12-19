import AABPoissonVirtualPathConcentration
import AABActualDriftRate
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
set_option maxHeartbeats 1000000

def poissonAcceptedMark {n K : ℕ} (A : PoissonVirtualRule n)
    (P : Finset (CheapPhysicalOffer n)) (t : ℝ) (e : CompleteEdge n) (w : ℝ) : ℝ :=
  if A (t,e,w) P (actualPoissonVirtualReplay K A P) then 1 else 0

def poissonPhysicalCoordinateFlux {n K : ℕ} (A : PoissonVirtualRule n) (i : Fin K) (M t : ℝ)
    (P : Finset (CheapPhysicalOffer n)) : ℝ :=
  ∑ e : CompleteEdge n, ∫ w in Ioc 0 (M/n), poissonCoordinateScore A i (t,e,w) P

theorem poisson_current_score_class {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : PoissonVirtualRule n) (i : Fin K) (t w : ℝ) (e : CompleteEdge n)
    (P : Finset (CheapPhysicalOffer n)) (hP : ∀ z∈P,z.1<t) (j : ActiveType K)
    (he : e∈classEdges (actualPoissonVirtualReplay K A P) K j) :
    poissonCoordinateScore A i (t,e,w) P =
      poissonAcceptedMark (K:=K) A P t e w * (classJump K j i/n) := by
  let b := actualPoissonVirtualReplay K A P
  have hb := actualPoissonVirtualReplay_valid K hK A P
  have hd := classEdges_delta b hb hn j e he i
  have hd' : virtualState (virtualMerge b K (b e.val.1) (b e.val.2)) K i -
      virtualState b K i = classJump K j i/n :=
    (eq_div_iff (by exact_mod_cast hn.ne' : (n:ℝ)≠0)).mpr (by simpa [mul_comm] using hd)
  have hF : P.filter (fun z => z.1<t) = P := Finset.filter_true_of_mem hP
  unfold poissonCoordinateScore poissonVirtualStep poissonAcceptedMark
  dsimp only
  rw [hF]
  change virtualState (if A (t,e,w) P b then virtualMerge b K (b e.val.1) (b e.val.2) else b) K i -
    virtualState b K i = (if A (t,e,w) P b then 1 else 0)*(classJump K j i/n)
  split <;> simp [hd']

theorem poisson_current_score_inactive {n K : ℕ}
    (A : PoissonVirtualRule n) (i : Fin K) (t w : ℝ) (e : CompleteEdge n)
    (P : Finset (CheapPhysicalOffer n))
    (he : actualPoissonVirtualReplay K A P e.val.1 = actualPoissonVirtualReplay K A P e.val.2) :
    poissonCoordinateScore A i (t,e,w) P = 0 := by
  unfold poissonCoordinateScore poissonVirtualStep
  dsimp only
  split
  · simp [virtualMerge,he]
  · simp

theorem poissonPhysicalCoordinateFlux_exact {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : PoissonVirtualRule n) (i : Fin K) (M t : ℝ)
    (P : Finset (CheapPhysicalOffer n)) (hP : ∀ z∈P,z.1<t) :
    poissonPhysicalCoordinateFlux A i M t P =
      ∑ j : ActiveType K, (classJump K j i/n) *
        ∑ e ∈ classEdges (actualPoissonVirtualReplay K A P) K j,
          ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w := by
  let b := actualPoissonVirtualReplay K A P
  let C := fun j : ActiveType K => classEdges b K j
  let α := fun e => ∫ w in Ioc 0 (M/n),poissonAcceptedMark (K:=K) A P t e w
  have hb := actualPoissonVirtualReplay_valid K hK A P
  have he (e : CompleteEdge n) :
      (∫ w in Ioc 0 (M/n),poissonCoordinateScore A i (t,e,w) P) =
      ∑ j : ActiveType K, if e∈C j then (classJump K j i/n)*α e else 0 := by
    by_cases ha : b e.val.1=b e.val.2
    · have hi (j : ActiveType K) := classEdges_inactive_none b e ha j
      simp [poisson_current_score_inactive A i t _ e P ha, C, hi]
    · obtain ⟨j,hj,hu⟩ := classEdges_active_existsUnique b hb e ha
      rw [Finset.sum_eq_single j]
      · simp only [show e∈C j from hj,if_true]
        simp_rw [poisson_current_score_class hn hK A i t _ e P hP j hj,integral_mul_const]
        dsimp [α]
        ring
      · intro q _ hq
        exact if_neg (fun hh => hq (hu q hh))
      · simp
  unfold poissonPhysicalCoordinateFlux
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun e : CompleteEdge n => e∈C j)) = C j by ext e; simp]

#print axioms poissonPhysicalCoordinateFlux_exact
end AABFluid

namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem cheapPhysicalClockFirst_integral_raw {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M) (f : CheapPhysicalOffer n → ℝ)
    (hf : Measurable f) :
    (cheapPoissonRate n h M:ℝ)*∫ z,f z ∂cheapPhysicalClockFirstLaw n h M =
      ∫ z,f z ∂(poissonRawTime h).prod (poissonRawLabelPrice n M) := by
  have H := cheapPoisson_clock_first_probability n hh.le hM.le
  have H' := cheapPoisson_clock_first n h M
  rw [show cheapPhysicalClockFirstLaw n h M = (cheapPoissonPointLaw n h M).map (clockFirstEquiv n)
    from H.map_eq.symm,
    integral_map H.measurable.aemeasurable hf.aestronglyMeasurable,
    cheapPoissonPointLaw_integral_intensity hn hh hM,
    ← integral_map H'.measurable.aemeasurable hf.aestronglyMeasurable,H'.map_eq]

theorem actualPoissonCoordinate_compensator_is_flux {n K : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hM : 0<M)
    (A : PoissonVirtualRule n) (i : Fin K) (S : Finset (CheapPhysicalOffer n)) (a : ℝ)
    (hf : Measurable (fun z : CheapPhysicalOffer n =>
      poissonCoordinateScore A i z (S.filter (fun w => w.1<z.1)))) :
    strictScoreCompensator (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
      Prod.fst (poissonCoordinateScore A i) a (S.filter (fun w => w.1<a)) =
      ∫ t in Iio a, poissonPhysicalCoordinateFlux A i M t (S.filter (fun w => w.1<t))
        ∂poissonRawTime h := by
  let F (z : CheapPhysicalOffer n) := poissonCoordinateScore A i z (S.filter (fun w => w.1<z.1))
  let b := poissonRawTime h
  let c := poissonRawLabelPrice n M
  let E : Set (CheapPhysicalOffer n) := {z | z.1<a}
  have hE : MeasurableSet E := measurable_fst measurableSet_Iio
  haveI : IsFiniteMeasure b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : IsFiniteMeasure c := by dsimp [c,poissonRawLabelPrice]; infer_instance
  have hF : Integrable F (b.prod c) := Integrable.of_bound hf.aestronglyMeasurable (2/(n:ℝ))
    (ae_of_all _ (fun z => poisson_coordinate_score_norm (by omega) (by have := i.isLt; omega) A i z _))
  have hF' := hF.indicator hE
  have he : (fun z : CheapPhysicalOffer n => if z.1<a then poissonCoordinateScore A i z
    ((S.filter (fun w => w.1<a)).filter (fun w => w.1<z.1)) else 0) = E.indicator F := by
    funext z
    by_cases hz : z.1<a
    · have hfil : (S.filter (fun w => w.1<a)).filter (fun w => w.1<z.1) =
          S.filter (fun w => w.1<z.1) := by
        ext y
        simp only [Finset.mem_filter]
        exact ⟨fun H => ⟨H.1.1,H.2⟩,fun H => ⟨⟨H.1,H.2.trans hz⟩,H.2⟩⟩
      simp [E,F,hz,hfil]
    · simp [E,hz]
  unfold strictScoreCompensator
  rw [he,cheapPhysicalClockFirst_integral_raw hn hh hM _ (hf.indicator hE),integral_prod _ hF']
  have Ein (t : ℝ) :
      (∫ y,E.indicator F (t,y) ∂c) =
        (Iio a).indicator (fun t => ∫ y,F (t,y) ∂c) t := by
    by_cases ht : t<a <;> simp [E,ht]
  change (∫ t,∫ y,E.indicator F (t,y) ∂c ∂b) = _
  rw [congrArg (fun f : ℝ→ℝ => ∫ t,f t ∂b) (funext Ein),integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  unfold poissonPhysicalCoordinateFlux
  have hft : Integrable (fun y : CompleteEdge n×ℝ => F (t,y)) c :=
    Integrable.of_bound (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (ae_of_all _ (fun y => poisson_coordinate_score_norm (by omega)
        (by have := i.isLt; omega) A i (t,y) _))
  unfold c poissonRawLabelPrice at hft ⊢
  dsimp only
  rw [integral_prod _ hft,integral_count]

#print axioms actualPoissonCoordinate_compensator_is_flux
end AABFluid
