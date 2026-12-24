import CriticalRange.ActualFBMAnchorTransport
import CriticalRange.CriticalDyadicRows
import CriticalRange.OrderedFactorialMoments

/-! Iterate the actual process-space ball insertion inequality. Keep
the original anchor in the finite predictor, remove duplicate
predecessors only from the regression coordinates, and prove that
this leaves the event unchanged. A repeated target is handled by
the actual probability-one diagonal cap. -/

open Set Function MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ProbabilityTheory

namespace CriticalRange
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}

def literalCriticalKernelCoefficient (d : ℕ) (c ε : ℝ) : ℝ :=
  (4/Real.sqrt (2*Real.pi*c))^d*ε^d

def literalFBMClosedPrefixEvent (x : Ω × ParameterEuclidean N → EuclideanSpace ℝ (Fin d))
    (a : ParameterEuclidean N) (p : List (ParameterEuclidean N)) (r : ℝ) : Set Ω :=
  {ω | ∀ y∈p, dist (x (ω,y)) (x (ω,a)) ≤ r}

private theorem literal_predecessor_mem_le_max {T : Type*} (q : T → T → ℝ≥0∞)
    (b : T) (p : List T) {a : T} (ha : a∈p) :
    q a b ≤ predecessorMax q b p := by
  induction p with
  | nil => simp at ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with h|h
      · rw [h]
        exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

private theorem literal_predecessor_cons_event
    (x : Ω × ParameterEuclidean N → EuclideanSpace ℝ (Fin d))
    (a b : ParameterEuclidean N) (p : List (ParameterEuclidean N)) (r : ℝ) :
    literalFBMClosedPrefixEvent x a (b::p) r =
      {ω | ω∈literalFBMClosedPrefixEvent x a p r ∧ dist (x (ω,b)) (x (ω,a)) ≤ r} := by
  ext ω
  change (∀ y∈b::p, dist (x (ω,y)) (x (ω,a)) ≤ r) ↔
    (∀ y∈p, dist (x (ω,y)) (x (ω,a)) ≤ r) ∧ dist (x (ω,b)) (x (ω,a)) ≤ r
  constructor
  · intro h
    exact ⟨fun y hy => h y (List.mem_cons_of_mem _ hy),h b (List.mem_cons_self ..)⟩
  · rintro ⟨h,hb⟩ y hy
    rcases List.mem_cons.mp hy with hy|hy
    · simpa only [hy] using hb
    · exact h y hy

theorem literal_fbm_critical_actual_prefix_step (P : Measure Ω)
    (x : Ω × ParameterEuclidean N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H c ε : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hc : 0<c) (hε : 0≤ε) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c)
    (a b : ParameterEuclidean N) (p : List (ParameterEuclidean N)) (ha : a∈p) :
    P (literalFBMClosedPrefixEvent x a (b::p) (2*ε)) ≤
      P (literalFBMClosedPrefixEvent x a p (2*ε)) *
        predecessorMax (criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε)) b p := by
  classical
  let q : ParameterEuclidean N → ParameterEuclidean N → ℝ≥0∞ :=
    criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε)
  by_cases hb : b∈p
  · have hq : 1 ≤ predecessorMax q b p := by
      refine (le_of_eq ?_).trans (literal_predecessor_mem_le_max q b p hb)
      simp [q,criticalSmallBallKernel]
    rw [literal_predecessor_cons_event]
    refine (measure_mono (fun _ h => h.1)).trans ?_
    exact (mul_one _).symm.le.trans (mul_le_mul_left' hq _)
  have hba : b≠a := fun h => hb (h.symm ▸ ha)
  let s := p.toFinset.erase a
  let J := ↥s
  let I := Option (Option J)
  let t : I → ParameterEuclidean N
    | none => a
    | some none => b
    | some (some j) => j.1
  let j : Option J → I := some
  let u : Option J → ParameterEuclidean N := fun k => t (j k)-t none
  let F := literalFBMAnchoredSplitEval x t none j
  let A : Set (Fin d → J → ℝ) := {z | ∀ k : J,
    ‖(toLp (2:ℝ≥0∞) (fun i => z i k) : EuclideanSpace ℝ (Fin d))‖ ≤ 2*ε}
  have hA : MeasurableSet A := by
    have hAI : A = ⋂ k : J, {z | ‖(toLp (2:ℝ≥0∞) (fun i => z i k) :
          EuclideanSpace ℝ (Fin d))‖ ≤ 2*ε} := by
      ext z
      simp only [A,mem_iInter,mem_setOf_eq]
    rw [hAI]
    refine MeasurableSet.iInter (fun k => measurableSet_le ?_ measurable_const)
    exact (PiLp.continuous_toLp (2:ℝ≥0∞) (fun _ : Fin d => ℝ)).norm.measurable.comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply k).comp (measurable_pi_apply i)))
  have hjmem (k : J) : k.1 ∈ p := by
    simpa only [List.mem_toFinset] using (Finset.mem_erase.mp k.2).2
  have hja (k : J) : k.1 ≠ a := (Finset.mem_erase.mp k.2).1
  have hsubj (k : J) : u (some k) = k.1-a := rfl
  have hut : u none = b-a := rfl
  have hp : Injective (fun k : J => u (some k)) := by
    intro k l hkl
    apply Subtype.ext
    simp only [hsubj] at hkl
    exact sub_left_inj.mp hkl
  have hp0 (k : J) : u (some k) ≠ 0 := sub_ne_zero.mpr (hja k)
  let D := insert ‖u none‖ (Finset.univ.image (fun k : J => ‖u none-u (some k)‖))
  have hD : D.Nonempty := ⟨‖u none‖,Finset.mem_insert_self _ _⟩
  let δ := literalAnchoredNearestPredecessor u
  have heD : δ = D.min' hD := rfl
  have hdpos (z : ℝ) (hz : z∈D) : 0<z := by
    rcases Finset.mem_insert.mp hz with he|hz
    · rw [he,hut]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hba)
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
      rw [hut,hsubj,sub_sub_sub_cancel_right]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hb (h.symm ▸ hjmem k)))
  have hδ : 0<δ := by rw [heD]; exact (Finset.lt_min'_iff D hD).2 hdpos
  have hδmem : δ∈D := by rw [heD]; exact Finset.min'_mem D hD
  have hδatt : ∃ z∈p, δ=dist b z := by
    rcases Finset.mem_insert.mp hδmem with he|he
    · exact ⟨a,ha,he.trans (by rw [hut,dist_eq_norm])⟩
    · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
      exact ⟨k.1,hjmem k,hk.symm.trans (by rw [hut,hsubj,sub_sub_sub_cancel_right,dist_eq_norm])⟩
  have hQ : min 1 (ENNReal.ofReal (literalCriticalKernelCoefficient d c ε/δ^N)) ≤
      predecessorMax q b p := by
    obtain ⟨z,hz,hez⟩ := hδatt
    have hqz : q z b = min 1 (ENNReal.ofReal (literalCriticalKernelCoefficient d c ε/δ^N)) := by
      simp only [q,criticalSmallBallKernel,← hez,hδ.ne',if_false,ENNReal.ofReal_min,ENNReal.ofReal_one]
    rw [← hqz]
    exact literal_predecessor_mem_le_max q b p hz
  have hy (ω : Ω) (k : J) :
      ‖(toLp (2:ℝ≥0∞) (fun i => (F ω i).1 k) : EuclideanSpace ℝ (Fin d))‖ =
        dist (x (ω,k.1)) (x (ω,a)) := by
    rw [dist_eq_norm]
    congr 1
  have hPred (ω : Ω) : (fun i => (F ω i).1)∈A ↔
      ω∈literalFBMClosedPrefixEvent x a p (2*ε) := by
    change (∀ k : J, ‖(toLp (2:ℝ≥0∞) (fun i => (F ω i).1 k) :
        EuclideanSpace ℝ (Fin d))‖≤2*ε) ↔ ∀ y∈p, dist (x (ω,y)) (x (ω,a)) ≤ 2*ε
    simp_rw [hy]
    constructor
    · intro h y hY
      by_cases hYa : y=a
      · rw [hYa,dist_self]
        positivity
      · have hs : y∈s := Finset.mem_erase.mpr ⟨hYa,List.mem_toFinset.mpr hY⟩
        exact h ⟨y,hs⟩
    · exact fun h k => h k.1 (hjmem k)
  have hleft : {ω | (fun i => (F ω i).1)∈A ∧ dist (x (ω,b)) (x (ω,a))≤2*ε} =
      literalFBMClosedPrefixEvent x a (b::p) (2*ε) := by
    rw [literal_predecessor_cons_event]
    ext ω
    exact and_congr (hPred ω) Iff.rfl
  have hright : {ω | (fun i => (F ω i).1)∈A} = literalFBMClosedPrefixEvent x a p (2*ε) :=
    Set.ext hPred
  have hStep := literal_fbm_anchored_process_ball_step d N P x hx H c ε law hH hc hε hcrit
    hpitt t none j hp hp0 hδ A hA
  change P {ω | (fun i => (F ω i).1)∈A ∧ dist (x (ω,b)) (x (ω,a))≤2*ε} ≤
    P {ω | (fun i => (F ω i).1)∈A} * min 1
      (ENNReal.ofReal (literalCriticalKernelCoefficient d c ε/δ^N)) at hStep
  rw [hleft,hright] at hStep
  exact hStep.trans (mul_le_mul_left' hQ _)

theorem literal_fbm_critical_actual_ordered_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H c ε : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hc : 0<c) (hε : 0≤ε) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c)
    (a : ParameterEuclidean N) (m : ℕ) (t : Fin m → ParameterEuclidean N) :
    P {ω | ∀ i, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε} ≤
      orderedEnvelope (criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε)) m [a] t := by
  let q : ParameterEuclidean N → ParameterEuclidean N → ℝ≥0∞ :=
    criticalSmallBallKernel N (literalCriticalKernelCoefficient d c ε)
  have Hrec (m : ℕ) (p : List (ParameterEuclidean N)) (ha : a∈p)
      (t : Fin m → ParameterEuclidean N) :
      P {ω | ω∈literalFBMClosedPrefixEvent x a p (2*ε) ∧
        ∀ i, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε} ≤
        P (literalFBMClosedPrefixEvent x a p (2*ε))*orderedEnvelope q m p t := by
    induction m generalizing p with
    | zero =>
      have he : {ω | ω∈literalFBMClosedPrefixEvent x a p (2*ε) ∧
          ∀ i, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε} = literalFBMClosedPrefixEvent x a p (2*ε) := by
        ext ω
        simp
      rw [he,orderedEnvelope,mul_one]
    | succ m ih =>
      have he : {ω | ω∈literalFBMClosedPrefixEvent x a p (2*ε) ∧
          ∀ i, dist (x (ω,t i)) (x (ω,a)) ≤ 2*ε} =
          {ω | ω∈literalFBMClosedPrefixEvent x a (t 0::p) (2*ε) ∧
            ∀ i : Fin m, dist (x (ω,t i.succ)) (x (ω,a)) ≤ 2*ε} := by
        rw [literal_predecessor_cons_event]
        ext ω
        simp only [mem_setOf_eq,Fin.forall_fin_succ,and_assoc]
      rw [he]
      apply (ih (t 0::p) (List.mem_cons_of_mem _ ha) (fun i => t i.succ)).trans
      rw [orderedEnvelope,← mul_assoc]
      exact mul_le_mul_right' (literal_fbm_critical_actual_prefix_step P x hx H c ε law
        hH hc hε hcrit hpitt a (t 0) p ha) _
  have hwhole : literalFBMClosedPrefixEvent x a [a] (2*ε) = univ := by
    ext ω
    have h2 : 0≤2*ε := by positivity
    simp [literalFBMClosedPrefixEvent,h2]
  have h := Hrec m [a] (List.mem_cons_self ..) t
  simpa only [hwhole,mem_univ,true_and,measure_univ,one_mul,q] using h

end
end CriticalRange
