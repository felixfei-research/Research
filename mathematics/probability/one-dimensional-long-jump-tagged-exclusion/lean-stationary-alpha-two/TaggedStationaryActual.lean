import TaggedStationaryTime
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω]

structure StationarySignOccupations (μ : Measure Ω) (ρ : ℝ) where
  value : Bool → ℕ → ℝ × Ω → ℝ
  measurable_value : ∀ d n, Measurable (value d n)
  binary_value : ∀ d n x, value d n x=0 ∨ value d n x=1
  independent : ∀ d s, Pairwise (fun i j => IndepFun (fun ω => value d i (s,ω)) (fun ω => value d j (s,ω)) μ)
  mean : ∀ d n s, (∫ ω,value d n (s,ω) ∂μ)=ρ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

noncomputable def jumpIntensity (η : StationarySignOccupations μ ρ) (θ A cPlus cMinus : ℝ)
    (x : ℝ×Ω) : ℂ :=
  (cPlus:ℂ) * (∑' n,oneSidedJumpTerm θ A n * ((1-η.value true n x : ℝ):ℂ)) +
  (cMinus:ℂ) * (∑' n,oneSidedJumpTerm (-θ) A n * ((1-η.value false n x : ℝ):ℂ))

noncomputable def actualJumpCompensator (η : StationarySignOccupations μ ρ)
    (θ T cPlus cMinus t : ℝ) (ω : Ω) : ℂ :=
  ∫ s in Icc 0 (T*t),jumpIntensity η θ (brownianScale T) cPlus cMinus (s,ω)

noncomputable def centeredSide (η : StationarySignOccupations μ ρ) (d : Bool) (θ A : ℝ)
    (x : ℝ×Ω) : ℂ :=
  ∑' n,oneSidedJumpTerm θ A n*((ρ-η.value d n x : ℝ):ℂ)

noncomputable def centeredIntensity (η : StationarySignOccupations μ ρ) (θ A cPlus cMinus : ℝ)
    (x : ℝ×Ω) : ℂ :=
  (cPlus:ℂ)*centeredSide η true θ A x+(cMinus:ℂ)*centeredSide η false (-θ) A x

theorem occ_weight_norm (η : StationarySignOccupations μ ρ) {u : ℝ} (h0 : 0≤u) (h1 : u≤1)
    (d : Bool) (n : ℕ) (x : ℝ×Ω) : ‖((u-η.value d n x : ℝ):ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases η.binary_value d n x with h|h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem weighted_occ_norm_summable (η : StationarySignOccupations μ ρ) {u : ℝ}
    (h0 : 0≤u) (h1 : u≤1) (d : Bool) (x : ℝ×Ω) (θ A : ℝ) (hA : 0<A) :
    Summable (fun n => ‖oneSidedJumpTerm θ A n*((u-η.value d n x : ℝ):ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_jump_norm θ A hA)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (occ_weight_norm η h0 h1 d n x)

theorem measurable_centered_side (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (d : Bool) (θ A : ℝ) (hA : 0<A) :
    Measurable (centeredSide η d θ A) := by
  refine measurable_of_tendsto_metrizable (f:=fun N x => ∑ n∈Finset.range N,
      oneSidedJumpTerm θ A n*((ρ-η.value d n x : ℝ):ℂ)) (fun N => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact Finset.measurable_sum _ (fun n _ => measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (η.measurable_value d n))))
  · intro x
    exact (weighted_occ_norm_summable η h0 h1 d x θ A hA).of_norm.hasSum.tendsto_sum_nat

theorem centered_side_norm (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (d : Bool) (θ A : ℝ) (hA : 0<A) (x : ℝ×Ω) :
    ‖centeredSide η d θ A x‖ ≤ ∑' n,‖oneSidedJumpTerm θ A n‖ := by
  have ha := weighted_occ_norm_summable η h0 h1 d x θ A hA
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (occ_weight_norm η h0 h1 d n x))
    (summable_jump_norm θ A hA))

noncomputable def fixedVariance (ρ θ cPlus cMinus : ℝ) :=
  (2*cPlus^2*(ρ*(1-ρ))*varianceEnvelope θ^2+2*cMinus^2*(ρ*(1-ρ))*varianceEnvelope (-θ)^2) *
    ∑' n : ℕ,1/((n:ℝ)+1)^2

theorem centered_side_variance (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (d : Bool) (θ A s : ℝ) (hA : 0<A) :
    (∫ ω, ‖centeredSide η d θ A (s,ω)‖^2 ∂μ) ≤
      (ρ*(1-ρ))*((varianceEnvelope θ / A^2)^2 * ∑' n : ℕ,1/((n:ℝ)+1)^2) := by
  have ha := square_jump_summable_bound θ A hA
  change (∫ ω, ‖stationaryCenteredSeries (oneSidedJumpTerm θ A)
      (fun n ω => η.value d n (s,ω)) ρ ω‖^2 ∂μ)≤_
  rw [stationary_centered_series_variance _ (fun n ω => η.value d n (s,ω)) ρ h0 h1 (summable_jump_norm θ A hA) ha.1
    (fun n => (η.measurable_value d n).comp (measurable_const.prodMk measurable_id))
    (fun n => Eventually.of_forall (fun ω => η.binary_value d n (s,ω)))
    (η.independent d s) (fun n => η.mean d n s)]
  exact mul_le_mul_of_nonneg_left ha.2 (mul_nonneg h0 (sub_nonneg.mpr h1))


theorem actual_side_decompose (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (d : Bool) (θ A : ℝ) (hA : 0<A) (x : ℝ×Ω) :
    (∑' n,oneSidedJumpTerm θ A n*((1-η.value d n x : ℝ):ℂ)) =
      oneSidedExponent θ A*((1-ρ : ℝ):ℂ)+centeredSide η d θ A x := by
  have hS := (summable_jump_norm θ A hA).of_norm
  have hC := (weighted_occ_norm_summable η h0 h1 d x θ A hA).of_norm
  have hDecomp (n : ℕ) :
      oneSidedJumpTerm θ A n*((1-η.value d n x : ℝ):ℂ) =
      oneSidedJumpTerm θ A n*((1-ρ : ℝ):ℂ)+
        oneSidedJumpTerm θ A n*((ρ-η.value d n x : ℝ):ℂ) := by
    push_cast
    ring
  simp only [hDecomp,oneSidedExponent,centeredSide]
  rw [(hS.mul_right _).tsum_add hC,tsum_mul_right]

theorem actual_decompose (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (θ A cPlus cMinus : ℝ) (hA : 0<A) (x : ℝ×Ω) :
    jumpIntensity η θ A cPlus cMinus x = centeredIntensity η θ A cPlus cMinus x +
      ((1-ρ : ℝ):ℂ)*((cPlus:ℂ)*oneSidedExponent θ A+(cMinus:ℂ)*oneSidedExponent (-θ) A) := by
  rw [jumpIntensity,actual_side_decompose η h0 h1 _ _ A hA,
    actual_side_decompose η h0 h1 _ _ A hA,centeredIntensity]
  ring

theorem centered_intensity_measurable (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1) (θ A cPlus cMinus : ℝ) (hA : 0<A) :
    Measurable (centeredIntensity η θ A cPlus cMinus) :=
  (measurable_const.mul (measurable_centered_side η h0 h1 true θ A hA)).add
    (measurable_const.mul (measurable_centered_side η h0 h1 false (-θ) A hA))

noncomputable def centeredSup (θ A cPlus cMinus : ℝ) :=
  |cPlus| *(∑' n,‖oneSidedJumpTerm θ A n‖)+|cMinus| *(∑' n,‖oneSidedJumpTerm (-θ) A n‖)

theorem centeredSup_nonneg (θ A cPlus cMinus : ℝ) : 0≤centeredSup θ A cPlus cMinus :=
  add_nonneg (mul_nonneg (abs_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _)))
    (mul_nonneg (abs_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _)))

theorem centered_intensity_bound (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (θ A cPlus cMinus : ℝ) (hA : 0<A) (x : ℝ×Ω) :
    ‖centeredIntensity η θ A cPlus cMinus x‖≤centeredSup θ A cPlus cMinus := by
  unfold centeredIntensity centeredSup
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (centered_side_norm η h0 h1 true θ A hA x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (centered_side_norm η h0 h1 false (-θ) A hA x) (abs_nonneg _))

theorem centered_intensity_variance (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (θ A cPlus cMinus s : ℝ) (hA : 0<A) :
    (∫ ω, ‖centeredIntensity η θ A cPlus cMinus (s,ω)‖^2 ∂μ) ≤ fixedVariance ρ θ cPlus cMinus / A^4 := by
  let f d φ ω := ‖centeredSide η d φ A (s,ω)‖^2
  have hF d φ : Integrable (f d φ) μ := by
    have hm : Measurable (fun ω => centeredSide η d φ A (s,ω)) := (measurable_centered_side η h0 h1 d φ A hA).comp
      (measurable_const.prodMk (measurable_id : Measurable (id : Ω→Ω)))
    refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
      ((∑' n,‖oneSidedJumpTerm φ A n‖)^2) (Eventually.of_forall (fun ω => ?_))
    change ‖‖centeredSide η d φ A (s,ω)‖^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (centered_side_norm η h0 h1 d φ A hA (s,ω)) 2
  let cp := 2*cPlus^2
  let cm := 2*cMinus^2
  have hh (ω : Ω) : ‖centeredIntensity η θ A cPlus cMinus (s,ω)‖^2≤cp*f true θ ω+cm*f false (-θ) ω := by
    unfold centeredIntensity
    have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
      ((cPlus:ℂ)*centeredSide η true θ A (s,ω)) ((cMinus:ℂ)*centeredSide η false (-θ) A (s,ω))) 2
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hb
    refine hb.trans ?_
    change _ ≤ 2*cPlus^2*‖centeredSide η true θ A (s,ω)‖^2+
      2*cMinus^2*‖centeredSide η false (-θ) A (s,ω)‖^2
    rw [←sq_abs cPlus,←sq_abs cMinus]
    nlinarith only [sq_nonneg (|cPlus| *‖centeredSide η true θ A (s,ω)‖ -
      |cMinus| *‖centeredSide η false (-θ) A (s,ω)‖)]
  have hi := integral_mono_of_nonneg (μ:=μ) (Eventually.of_forall (fun ω => sq_nonneg
    ‖centeredIntensity η θ A cPlus cMinus (s,ω)‖))
    (((hF true θ).const_mul cp).add ((hF false (-θ)).const_mul cm)) (Eventually.of_forall hh)
  change _ ≤ (∫ ω,cp*f true θ ω+cm*f false (-θ) ω ∂μ) at hi
  rw [integral_add ((hF true θ).const_mul cp) ((hF false (-θ)).const_mul cm),
    integral_const_mul,integral_const_mul] at hi
  refine hi.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (centered_side_variance η h0 h1 true θ A s hA) (by dsimp [cp]; positivity))
    (mul_le_mul_of_nonneg_left (centered_side_variance η h0 h1 false (-θ) A s hA) (by dsimp [cm]; positivity))).trans ?_)
  dsimp only [cp,cm,fixedVariance]
  field_simp [hA.ne']
  ring_nf
  exact le_rfl
end TaggedAlphaTwo
