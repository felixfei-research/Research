import FA1FStationaryCompact
open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace FA1FFront

def atomObs {m : ℕ} (u : FiniteState m) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨prefixIndicator u,continuous_of_prefixObservable (prefixIndicator_prefix u)⟩

lemma atomObs_mean {m : ℕ} (u : FiniteState m) (μ : Measure State) [IsProbabilityMeasure μ] :
    FrontObsMean (atomObs u) μ=prefixLaw μ u := by
  unfold FrontObsMean
  have E : (fun x=>(atomObs u) x)=(prefixAtom u).indicator (fun _=>1) := by
    funext x
    simp [atomObs,prefixIndicator,prefixAtom,Set.indicator]
  rw [E,integral_indicator (prefixAtom_measurable u),integral_const,
    Measure.real_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  rfl

def AtomIndex := Σ m : ℕ, FiniteState m

instance atomIndexCountable : Countable AtomIndex := by unfold AtomIndex; infer_instance
instance atomIndexEncodable : Encodable AtomIndex := Encodable.ofCountable _

def enumerateFrontAtom (n : ℕ) : AtomIndex :=
  (Encodable.decode n).getD ⟨0,fun _=>false⟩

lemma enumerateFrontAtom_surjective : Function.Surjective enumerateFrontAtom := by
  intro a
  refine ⟨Encodable.encode a,?_⟩
  unfold enumerateFrontAtom
  rw [Encodable.encodek]
  rfl

def separatingObs (n : ℕ) : FrontContinuumObs :=
  atomObs (enumerateFrontAtom n).2

def frontIntegralCLM (μ : Measure State) [IsProbabilityMeasure μ] : FrontContinuumObs →L[ℝ] ℝ :=
  ({ toFun := fun f => FrontObsMean f μ
     map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
     map_smul' := fun c f => integral_const_mul c _ } : FrontContinuumObs →ₗ[ℝ] ℝ).mkContinuous
    1 (fun f=>by simpa only [one_mul,Real.norm_eq_abs] using frontObsMean_bounded f μ)

theorem front_probability_ext_separating (μ ν : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ∀ n, FrontObsMean (separatingObs n) μ=FrontObsMean (separatingObs n) ν) : μ=ν := by
  have Hm (m : ℕ) (u : FiniteState m) : prefixLaw μ u=prefixLaw ν u := by
    obtain ⟨n,hn⟩ := enumerateFrontAtom_surjective ⟨m,u⟩
    have H' := H n
    unfold separatingObs at H'
    rw [hn,atomObs_mean,atomObs_mean] at H'
    exact H'
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have H' (m : ℕ) : FrontObsMean (truncateObservable m f) μ=FrontObsMean (truncateObservable m f) ν := by
    unfold FrontObsMean
    change (∫ x,f (extendState m (restrictState m x)) ∂μ)=∫ x,f (extendState m (restrictState m x)) ∂ν
    rw [prefix_integral_exact (fun u => f (extendState m u)) μ,
      prefix_integral_exact (fun u => f (extendState m u)) ν]
    simp_rw [Hm]
  have Hμ := ((frontIntegralCLM μ).continuous.tendsto f).comp (truncateObservable_norm_limit f)
  have Hν := ((frontIntegralCLM ν).continuous.tendsto f).comp (truncateObservable_norm_limit f)
  exact tendsto_nhds_unique Hμ (Hν.congr (fun m=>(H' m).symm))

def frontSelectClass (K : Measure State→Prop) (f : ℕ→FrontContinuumObs) :
    ℕ → Measure State→Prop
  | 0 => K
  | n+1 => fun μ => frontSelectClass K f n μ ∧
      FrontObsMean (f n) μ=frontSup (frontSelectClass K f n) (f n)

lemma frontSelectClass_closed (K : Measure State→Prop) (hK : FrontClosedClass K)
    (f : ℕ→FrontContinuumObs) (n : ℕ) : FrontClosedClass (frontSelectClass K f n) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact frontClosedClass_mean_eq _ ih _ _

lemma frontSelectClass_nonempty (K : Measure State→Prop) (hK : FrontClosedClass K)
    (h0 : (FrontAdmissible K).Nonempty) (f : ℕ→FrontContinuumObs) (n : ℕ) :
    (FrontAdmissible (frontSelectClass K f n)).Nonempty := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨μ,hμ,H⟩ := frontSup_attained _ (f n) (frontSelectClass_closed K hK f n) ih
    exact ⟨μ,⟨hμ.1,hμ.2,H⟩⟩

lemma frontSelectClass_anti (K : Measure State→Prop) (f : ℕ→FrontContinuumObs)
    (μ : Measure State) : Antitone (fun n=>frontSelectClass K f n μ) := by
  apply antitone_nat_of_succ_le
  intro n H
  exact H.1

theorem frontSelect_all (K : Measure State→Prop) (hK : FrontClosedClass K)
    (h0 : (FrontAdmissible K).Nonempty) (f : ℕ→FrontContinuumObs) :
    ∃ μ, IsProbabilityMeasure μ ∧ ∀ n, frontSelectClass K f n μ := by
  have H (n : ℕ) : ∃ μ, IsProbabilityMeasure μ ∧ frontSelectClass K f n μ :=
    frontSelectClass_nonempty K hK h0 f n
  choose μ hμ using H
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U:Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨ν,hν,HT⟩ := actual_front_weak_ultralimit U μ (fun n=>(hμ n).1)
  refine ⟨ν,hν,fun n=>?_⟩
  apply frontSelectClass_closed K hK f n U hU μ ν HT
  exact (eventually_ge_atTop n |>.filter_mono hU).mono
    (fun k hk=>frontSelectClass_anti K f (μ k) hk (hμ k).2)

#print axioms frontSelect_all

lemma selected_midpoint_test_eq (K : Measure State→Prop) (f : ℕ→FrontContinuumObs)
    (ν μp μm : Measure State) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hν : ∀ n, frontSelectClass K f n ν)
    (E : (1/2:ℝ≥0∞) • μp+(1/2:ℝ≥0∞) • μm=ν)
    (hp : K μp) (hm : K μm) :
    ∀ n, FrontObsMean (f n) μp=FrontObsMean (f n) ν := by
  have H (n : ℕ) : frontSelectClass K f n μp ∧ frontSelectClass K f n μm := by
    induction n with
    | zero => exact ⟨hp,hm⟩
    | succ n ih =>
      have HP := frontSup_bound (frontSelectClass K f n) (f n) μp ⟨inferInstance,ih.1⟩
      have HM := frontSup_bound (frontSelectClass K f n) (f n) μm ⟨inferInstance,ih.2⟩
      have Hν := (hν (n+1)).2
      have He := (frontObsMean_midpoint (f n) μp μm).symm
      rw [E,Hν] at He
      exact ⟨⟨ih.1,by linarith only [HP,HM,He]⟩,⟨ih.2,by linarith only [HP,HM,He]⟩⟩
  intro n
  exact ((H (n+1)).1).2.trans (hν (n+1)).2.symm

def driftObs (q : ℝ) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact ⟨frontDrift q,continuous_of_prefixObservable (m:=1)
    (by intro x y H; unfold frontDrift; rw [H 0 (by omega)])⟩

lemma driftObs_mean (q : ℝ) (ρ : Measure State) :
    FrontObsMean (driftObs q) ρ=invariantDrift q ρ := rfl

/-- Among the actual stationary probability laws there is an extreme minimizer
of the true drift, once nonemptiness is established. No general Choquet theorem
is assumed; the compact selection uses the actual countable cylinder tests. -/
theorem actual_stationary_extreme_drift_minimizer {q : ℝ}
    (h0 : (FrontAdmissible (StationaryFront q)).Nonempty) :
    ∃ μ, IsProbabilityMeasure μ ∧ ExtremalStationaryFront q μ ∧
      ∀ ν∈FrontAdmissible (StationaryFront q), invariantDrift q μ ≤ invariantDrift q ν := by
  let f := -(driftObs q)
  let c := frontSup (StationaryFront q) f
  let K (ν : Measure State) := StationaryFront q ν ∧ FrontObsMean f ν=c
  have Hf (ν : Measure State) [IsProbabilityMeasure ν] : FrontObsMean f ν = -invariantDrift q ν := by
    change (∫ x,-frontDrift q x ∂ν)=_
    rw [integral_neg]
    rfl
  have hK : FrontClosedClass K := frontClosedClass_mean_eq _ (stationary_front_closed q) _ _
  have hKne : (FrontAdmissible K).Nonempty := by
    obtain ⟨μ,hμ,H⟩ := frontSup_attained (StationaryFront q) f (stationary_front_closed q) h0
    exact ⟨μ,⟨hμ.1,hμ.2,H⟩⟩
  obtain ⟨μ,hμ,H⟩ := frontSelect_all K hK hKne separatingObs
  letI := hμ
  have H0 : K μ := H 0
  refine ⟨μ,hμ,⟨H0.1,?_⟩,?_⟩
  · intro νp νm hνp hνm hp hm E
    letI := hνp
    letI := hνm
    have Hp := frontSup_bound (StationaryFront q) f νp ⟨hνp,hp⟩
    have Hm := frontSup_bound (StationaryFront q) f νm ⟨hνm,hm⟩
    have HV := frontObsMean_midpoint f νp νm
    rw [E,H0.2] at HV
    change FrontObsMean f νp≤c at Hp
    change FrontObsMean f νm≤c at Hm
    have hkp : K νp := ⟨hp,by linarith only [Hp,Hm,HV]⟩
    have hkm : K νm := ⟨hm,by linarith only [Hp,Hm,HV]⟩
    exact front_probability_ext_separating νp μ
      (selected_midpoint_test_eq K separatingObs μ νp νm H E hkp hkm)
  · intro ν hν
    letI := hν.1
    have HV := frontSup_bound (StationaryFront q) f ν hν
    change FrontObsMean f ν ≤ c at HV
    rw [← H0.2,Hf μ,Hf ν] at HV
    exact neg_le_neg_iff.mp HV

theorem actual_all_stationary_uniform_drift_pos {q : ℝ} (hq : 0<q) (hQ : q<1)
    (h0 : (FrontAdmissible (StationaryFront q)).Nonempty) :
    ∃ v : ℝ, 0<v ∧ ∀ ν∈FrontAdmissible (StationaryFront q), v ≤ invariantDrift q ν := by
  obtain ⟨μ,hμ,he,hmin⟩ := actual_stationary_extreme_drift_minimizer h0
  letI := hμ
  exact ⟨invariantDrift q μ,actual_extremal_stationary_drift_pos hq hQ μ he,hmin⟩

#print axioms actual_all_stationary_uniform_drift_pos
end FA1FFront
