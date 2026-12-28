import ASEPActualCutoffPhysicalOrbit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualSummableDominatedCount {α:Type*} [Countable α] (f:ℕ→α→ℝ) (g:α→ℝ)
    (hg:Summable g) (hg0:∀x,0≤g x)
    (hf:∀i x,0≤f i x) (hbound:∀i x,f i x≤g x)
    (hlim:∀x,Tendsto (fun i=>f i x) atTop (𝓝 0)):
    Tendsto (fun i=>∑'x,f i x) atTop (𝓝 0):=by
  letI : MeasurableSpace α := ⊤
  letI : DiscreteMeasurableSpace α := ⟨fun _=>MeasurableSpace.measurableSet_top⟩
  have hi:Integrable g Measure.count:=integrable_count_iff.mpr (by simpa [Real.norm_eq_abs,abs_of_nonneg (hg0 _)] using hg)
  have hfint:∀i,Integrable (f i) Measure.count:=by
    intro i
    apply integrable_count_iff.mpr
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hg
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hf i x)]
    exact hbound i x
  have H:=tendsto_integral_of_dominated_convergence (μ:=(Measure.count:Measure α)) (f:=fun _=>0) g
    (fun i=>Measurable.of_discrete.aestronglyMeasurable) hi
    (fun i=>Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hf i x)];exact hbound i x))
    (Eventually.of_forall hlim)
  have he:∀i,(∫x,f i x ∂Measure.count)=∑'x,f i x:=by
    intro i
    rw [integral_countable' (hfint i)]
    simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  simpa [he] using H

theorem actualJointDegreeRepCountable (n:ℕ):Countable (JointDegreeRep n):=
  (show Function.Injective (fun A:JointDegreeRep n=>A.val.val.val) from fun {_ _} h=>Subtype.ext (Subtype.ext (Subtype.ext h))).countable

theorem actualPhysicalBoundedMultiplierStrongMass (n:ℕ) (hn:0<n) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Tendsto (fun i=>homogeneousSqMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B)) atTop (𝓝 0):=by
  let U:=physicalJointSeq n g hg
  let V:=fun i A=>actualBoundedJointMultiplier (p i) (hp i) (hb i) (U A)
  have hmass:homogeneousSqMass n g≠⊤:=by
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=∑' B,‖g B‖^2))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum
    intro B;split_ifs <;> simp
  have hU:(∑' A:JointDegreeRep n,ENNReal.ofReal (‖U A‖^2))≠⊤:=by
    have he:homogeneousSqMass n g=(∑' A:JointDegreeRep n,ENNReal.ofReal (‖U A‖^2)):=by
      rw [homogeneousSqMass_joint n hn]
      apply tsum_congr
      intro A
      rw [actualJointOrbitNormSquare,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (U A))]
      rfl
    rwa [←he]
  have hS:Summable fun A:JointDegreeRep n=>‖U A‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hU
  let F:=fun i (A:JointDegreeRep n)=>‖V i A-U A‖^2
  let G:=fun A:JointDegreeRep n=>4*‖U A‖^2
  have hFG:∀ i A,F i A≤G A:=by
    intro i A
    have h1:‖V i A-U A‖≤2*‖U A‖:=(norm_sub_le _ _).trans (by linarith [actualBoundedJointMultiplierNorm (p i) (hp i) (hb i) (U A)])
    have h2:‖V i A-U A‖^2≤(2*‖U A‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1
    dsimp [F,G];nlinarith
  have hlimF:∀ A,Tendsto (fun i=>F i A) atTop (𝓝 0):=by
    intro A
    have hV:=actualBoundedJointMultiplierStrong p hp hb hlim (U A)
    have h0:Tendsto (fun i=>V i A-U A) atTop (𝓝 0):=by simpa [V] using hV.sub (tendsto_const_nhds (x:=U A))
    simpa [F] using h0.norm.pow 2
  letI:Countable (JointDegreeRep n):=actualJointDegreeRepCountable n
  have h:=actualSummableDominatedCount F G (hS.mul_left 4) (fun x=>by dsimp [G];positivity) (fun i x=>by dsimp [F];positivity) hFG hlimF
  have hEq:∀ i,homogeneousSqMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B)=ENNReal.ofReal (∑' A,F i A):=by
    intro i
    rw [homogeneousSqMass_joint n hn]
    have hSi:Summable (F i):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (hFG i) (hS.mul_left 4)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hSi]
    apply tsum_congr
    intro A
    simp_rw [actualPhysicalBoundedMultiplier_orbit n hn]
    change (∑'q:Fin 2→ℤ,ENNReal.ofReal (‖V i A q-U A q‖^2))=ENNReal.ofReal (‖V i A-U A‖^2)
    rw [actualJointOrbitNormSquare,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (V i A-U A))]
    rfl
  simp_rw [hEq]
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

#print axioms actualPhysicalBoundedMultiplierStrongMass
end
end ASEPTwoPin
