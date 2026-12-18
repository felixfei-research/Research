import MembraneCondKernel
open MeasureTheory ProbabilityTheory Filter Set
namespace MembraneLaw

abbrev CartesianPath := ℝ → ℝ×ℝ
abbrev CartSegment := ℚ → ℝ×ℝ

def clampTime (t x : ℝ) := max 0 (min t x)

def segment (t : ℝ) (f : CartesianPath) : CartSegment :=
  fun q => f (clampTime t (q:ℝ))

theorem measurable_segment (t : ℝ) : Measurable (segment t) :=
  measurable_pi_lambda _ (fun q => measurable_pi_apply (clampTime t (q:ℝ)))

theorem clamp_mem {t : ℝ} (ht : 0≤t) (x : ℝ) : clampTime t x ∈ Icc 0 t :=
  ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩

theorem clamp_id_of_mem {t x : ℝ} (hx : x∈Icc 0 t) : clampTime t x=x := by
  unfold clampTime
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem segment_equality_on_interval {t : ℝ} {f g : CartesianPath}
    (hf : Continuous f) (hg : Continuous g) :
    segment t f = segment t g → EqOn f g (Icc 0 t) := by
  intro he
  have hc : Continuous (clampTime t) := continuous_const.max (continuous_const.min continuous_id)
  have hfg : f ∘ (clampTime t) = g ∘ (clampTime t) :=
    (Rat.denseRange_cast (𝕜:=ℝ)).equalizer (hf.comp hc) (hg.comp hc) he
  intro x hx
  have hh := congrFun hfg x
  simpa only [Function.comp_apply,clamp_id_of_mem hx] using hh

structure PhysicalMembraneCouplings (P : Measure (CartesianPath×CartesianPath)) where
  law : ∀ n : ℕ, Measure (CartesianPath × (Fin (n+1)→CartesianPath))
  probability : ∀ n, IsProbabilityMeasure (law n)
  joint_same_driver : ∀ n i, Measure.map (fun x => (x.1,x.2 i)) (law n)=P
  continuous_solutions : ∀ n, ∀ᵐ x ∂law n, ∀ i, Continuous (x.2 i)
  separation : ∀ n t, 0<t → ∀ᵐ x ∂law n, Pairwise
    (fun i j => ∃ s∈Icc 0 t, x.2 i s≠x.2 j s)

noncomputable def segmentJoint (t : ℝ) (P : Measure (CartesianPath×CartesianPath)) :
    Measure (CartesianPath×CartSegment) :=
  P.map (fun x => (x.1,segment t x.2))

theorem segmentJoint_preserves_driver (t : ℝ) (P : Measure (CartesianPath×CartesianPath)) :
    (segmentJoint t P).fst=P.fst :=
  Measure.fst_map_prodMk ((measurable_segment t).comp measurable_snd)

instance (t : ℝ) (P : Measure (CartesianPath×CartesianPath)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (segmentJoint t P) :=
  Measure.isProbabilityMeasure_map (measurable_fst.prodMk ((measurable_segment t).comp measurable_snd)).aemeasurable

noncomputable def actual_membrane_couplings_to_segments (P : Measure (CartesianPath×CartesianPath))
    (F : PhysicalMembraneCouplings P) {t : ℝ} (ht : 0<t) :
    ActualJointLawFamily (segmentJoint t P) := by
  let g (n : ℕ) (p : CartesianPath × (Fin (n+1)→CartesianPath)) :=
    (p.1,fun i => segment t (p.2 i))
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
      (measurable_segment t).comp ((measurable_pi_apply i).comp measurable_snd)))
  refine ⟨fun n => (F.law n).map (g n),fun n => ?_,fun n i => ?_,fun n => ?_⟩
  · haveI := F.probability n
    exact Measure.isProbabilityMeasure_map (hg n).aemeasurable
  · let r (x : CartesianPath × (Fin (n+1)→CartSegment)) := (x.1,x.2 i)
    let r' (x : CartesianPath × (Fin (n+1)→CartesianPath)) := (x.1,x.2 i)
    let s' (x : CartesianPath×CartesianPath) := (x.1,segment t x.2)
    have hr : Measurable r := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hr' : Measurable r' := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hs' : Measurable s' := measurable_fst.prodMk ((measurable_segment t).comp measurable_snd)
    change Measure.map r (Measure.map (g n) (F.law n)) = Measure.map s' P
    calc
      _ = Measure.map (r ∘ g n) (F.law n) := Measure.map_map hr (hg n)
      _ = Measure.map (s' ∘ r') (F.law n) := rfl
      _ = Measure.map s' (Measure.map r' (F.law n)) := (Measure.map_map hs' hr').symm
      _ = _ := congrArg (Measure.map s') (F.joint_same_driver n i)
  · have hm : MeasurableSet {x : CartesianPath × (Fin (n+1)→CartSegment) | Function.Injective x.2} := by
      rw [show {x : CartesianPath × (Fin (n+1)→CartSegment) | Function.Injective x.2} =
        ⋂ (i : Fin (n+1)) (j : Fin (n+1)) (_ : i≠j), {x | x.2 i≠x.2 j} by
          ext x
          simp only [mem_setOf_eq,mem_iInter]
          exact ⟨fun h i j hij he => hij (h he),fun h i j he => by
            by_contra hij; exact h i j hij he⟩]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
        MeasurableSet.iInter (fun _ =>
          (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl)))
    rw [ae_map_iff (hg n).aemeasurable hm]
    filter_upwards [F.continuous_solutions n,F.separation n t ht] with x hC hS
    intro i j he
    by_contra hij
    obtain ⟨s,hs,hne⟩ := hS hij
    exact hne (segment_equality_on_interval (hC i) (hC j) he hs)

theorem actual_membrane_segments_conditionally_atomless (P : Measure (CartesianPath×CartesianPath))
    [IsProbabilityMeasure P] (F : PhysicalMembraneCouplings P) {t : ℝ} (ht : 0<t) :
    ∀ᵐ w ∂P.fst, ∀ z : CartSegment, ((segmentJoint t P).condKernel w) {z}=0 := by
  simpa only [segmentJoint_preserves_driver] using
    actual_conditional_membrane_atomless (segmentJoint t P)
      (actual_membrane_couplings_to_segments P F ht)

theorem actual_membrane_no_cartesian_driver_function (P : Measure (CartesianPath×CartesianPath))
    [IsProbabilityMeasure P] (F : PhysicalMembraneCouplings P) :
    ¬ ∃ f : CartesianPath→CartesianPath, Measurable f ∧ P=P.fst.map (fun w => (w,f w)) := by
  rintro ⟨f,hf,hP⟩
  have ht : 0<(1:ℝ) := zero_lt_one
  let g := segment 1 ∘ f
  have hg : Measurable g := (measurable_segment 1).comp hf
  apply actual_membrane_not_driver_function (segmentJoint 1 P)
    (actual_membrane_couplings_to_segments P F ht)
  refine ⟨g,hg,?_⟩
  rw [Measure.compProd_deterministic hg,segmentJoint_preserves_driver]
  let s (x : CartesianPath×CartesianPath) := (x.1,segment 1 x.2)
  let d (x : CartesianPath) := (x,f x)
  have hs : Measurable s := measurable_fst.prodMk ((measurable_segment 1).comp measurable_snd)
  have hd : Measurable d := measurable_id.prodMk hf
  change Measure.map s P = P.fst.map (fun w => (w,g w))
  calc
    _ = Measure.map s (P.fst.map d) := congrArg (Measure.map s) hP
    _ = Measure.map (s ∘ d) P.fst := Measure.map_map hs hd
    _ = _ := rfl

theorem actual_membrane_rational_segments_atomless_simultaneously
    (P : Measure (CartesianPath×CartesianPath)) [IsProbabilityMeasure P]
    (F : PhysicalMembraneCouplings P) :
    ∀ᵐ w ∂P.fst, ∀ t : ℚ, 0<t → ∀ z : CartSegment,
      ((segmentJoint (t:ℝ) P).condKernel w) {z}=0 := by
  refine ae_all_iff.mpr (fun t => ?_)
  by_cases ht : 0<t
  · filter_upwards [actual_membrane_segments_conditionally_atomless P F
      (show (0:ℝ)<(t:ℝ) by exact_mod_cast ht)] with w h
    exact fun _ => h
  · exact Eventually.of_forall (fun _ ht' => (ht ht').elim)

theorem actual_membrane_no_ae_cartesian_driver_function
    (P : Measure (CartesianPath×CartesianPath)) [IsProbabilityMeasure P]
    (F : PhysicalMembraneCouplings P) :
    ¬ ∃ f : CartesianPath→CartesianPath, AEMeasurable f P.fst ∧
      P=P.fst.map (fun w => (w,f w)) := by
  rintro ⟨f,hf,hP⟩
  apply actual_membrane_no_cartesian_driver_function P F
  refine ⟨hf.mk f,hf.measurable_mk,hP.trans (Measure.map_congr ?_)⟩
  filter_upwards [hf.ae_eq_mk] with w hw
  rw [hw]

end MembraneLaw
