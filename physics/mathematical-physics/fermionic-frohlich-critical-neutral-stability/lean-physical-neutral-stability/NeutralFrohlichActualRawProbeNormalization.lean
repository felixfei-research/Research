import NeutralFrohlichActualAggregateMaskMain

/-! Actual normalization of smooth compact aggregate conditional
profiles by their common squared-norm mass. Restoring the mass
cancels the inverse scaling of both the near potential and kinetic
energy. At zero mass the actual raw profiles vanish identically. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichLT
variable {E β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype β]

def scaledAggregate (c : ℝ) (u : β → PhysSpace → E) : β → PhysSpace → E :=
  fun j y => c • u j y

theorem scaledAggregate_mass (c : ℝ) (u : β → PhysSpace → E) (y : PhysSpace) :
    aggregateMass (scaledAggregate c u) y = c^2*aggregateMass u y := by
  simp only [aggregateMass,physicalMassDensity,scaledAggregate,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.mul_sum]

theorem scaledAggregate_kinetic_density (c : ℝ) (u : β → PhysSpace → E) (y : PhysSpace) :
    aggregateKineticDensity (scaledAggregate c u) y = c^2*aggregateKineticDensity u y := by
  have hf (j : β) : fderiv ℝ (scaledAggregate c u j) y =
      c • fderiv ℝ (u j) y := by
    change fderiv ℝ (c • u j) y = _
    rw [fderiv_const_smul_of_field]
    rfl
  simp only [aggregateKineticDensity,physicalCoordinateKinetic,hf,
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem scaledAggregate_kinetic (c : ℝ) (u : β → PhysSpace → E) :
    aggregateKinetic (scaledAggregate c u) = c^2*aggregateKinetic u := by
  simp_rw [aggregateKinetic,scaledAggregate_kinetic_density,integral_const_mul]

theorem scaledAggregate_nearest {n : ℕ} (a : Fin n → PhysSpace)
    (c : ℝ) (u : β → PhysSpace → E) :
    aggregateNearest a (scaledAggregate c u) = c^2*aggregateNearest a u := by
  unfold aggregateNearest
  simp_rw [scaledAggregate_mass]
  have he : (fun y => nearestAnchorWeight a y*(c^2*aggregateMass u y)) =
      fun y => c^2*(nearestAnchorWeight a y*aggregateMass u y) := by
    funext y; ring
  rw [he,integral_const_mul]

def normalizedAggregate (m : ℝ) (u : β → PhysSpace → E) : β → PhysSpace → E :=
  scaledAggregate (√m)⁻¹ u

theorem normalizeAggregate_restore {n : ℕ} (a : Fin n → PhysSpace)
    (m : ℝ) (hm : 0<m) (u : β → PhysSpace → E) :
    (∀ y,m*aggregateMass (normalizedAggregate m u) y = aggregateMass u y) ∧
    m*aggregateKinetic (normalizedAggregate m u) = aggregateKinetic u ∧
    m*aggregateNearest a (normalizedAggregate m u) = aggregateNearest a u := by
  have hc : m*((√m)⁻¹)^2=1 := by
    rw [inv_pow,Real.sq_sqrt hm.le,mul_inv_cancel₀ hm.ne']
  simp only [normalizedAggregate,scaledAggregate_mass,scaledAggregate_kinetic,
    scaledAggregate_nearest,←mul_assoc,hc,one_mul,true_and,implies_true]

theorem aggregate_zero_mass_profiles (u : β → PhysSpace → E)
    (hu : ∀ j,Continuous (u j)) (hc : ∀ j,HasCompactSupport (u j))
    (hm : (∫ y,aggregateMass u y)=0) : ∀ j,u j = 0 := by
  have hAE : aggregateMass u =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (aggregate_mass_nonneg u)
      (aggregate_mass_integrable u hu hc)).mp hm
  have h0 : aggregateMass u = 0 :=
    (volume : Measure PhysSpace).eq_of_ae_eq hAE (aggregate_mass_continuous u hu) continuous_const
  intro j
  funext y
  have hsum : (∑ i,‖u i y‖^2)=0 := congrFun h0 y
  have hle : ‖u j y‖^2 ≤ ∑ i,‖u i y‖^2 :=
    Finset.single_le_sum (fun i (_ : i∈Finset.univ) => sq_nonneg ‖u i y‖) (Finset.mem_univ j)
  rw [hsum] at hle
  have hn : ‖u j y‖=0 := by nlinarith [norm_nonneg (u j y)]
  exact norm_eq_zero.mp hn

/-- A positive raw conditional mass restores the physical estimate
without assuming any artificial normalized kinetic identity.
A zero mass forces true vanishing if the aggregate raw mass is a
finite multiple of the common fibre mass. -/
theorem raw_aggregate_probe_bound {n : ℕ} (a : Fin n → PhysSpace)
    (ha : Function.Injective a) (u : β → PhysSpace → E)
    (hu : ∀ j,ContDiff ℝ 1 (u j)) (hc : ∀ j,HasCompactSupport (u j))
    (m p K q b : ℝ) (hm : 0≤m)
    (hmass : (∫ y,aggregateMass u y)=m*p)
    (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hLT : 0<m →
      (K/q^(2/3:ℝ))*(∫ y,aggregateMass (normalizedAggregate m u) y^(5/3:ℝ)) ≤
        aggregateKinetic (normalizedAggregate m u)) :
    b*aggregateNearest a u -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*m*
        allAnchorInversePenalty a ≤ aggregateKinetic u := by
  by_cases hzero : m=0
  · have hM0 : (∫ y,aggregateMass u y)=0 := by simpa [hzero] using hmass
    have hU := aggregate_zero_mass_profiles u (fun j => (hu j).continuous) hc hM0
    have hz : u = 0 := funext hU
    subst u
    simp [aggregateNearest,aggregateMass,physicalMassDensity,aggregateKinetic,aggregateKineticDensity,
      physicalCoordinateKinetic,hzero]
  · have hpos : 0<m := lt_of_le_of_ne hm (Ne.symm hzero)
    let v := normalizedAggregate m u
    have hv (j : β) : ContDiff ℝ 1 (v j) := (hu j).const_smul _
    have hvc (j : β) : HasCompactSupport (v j) := by
      change HasCompactSupport ((√m)⁻¹ • u j)
      exact (hc j).smul_left
    have hh := aggregate_probe_bound_all_anchor_counts a ha v hv hvc K q b hK hq hb hbSmall (hLT hpos)
    obtain ⟨_,hT,hP⟩ := normalizeAggregate_restore a m hpos u
    have h := mul_le_mul_of_nonneg_left hh hm
    change m*(b*aggregateNearest a v-
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*allAnchorInversePenalty a)
      ≤ m*aggregateKinetic v at h
    change m*aggregateKinetic v=aggregateKinetic u at hT
    change m*aggregateNearest a v=aggregateNearest a u at hP
    calc
      _ = m*(b*aggregateNearest a v-
          (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*allAnchorInversePenalty a) := by
        rw [←hP]
        ring
      _ ≤ _ := h.trans_eq hT

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.scaledAggregate_mass
#print axioms NeutralFrohlichGram.scaledAggregate_kinetic
#print axioms NeutralFrohlichGram.scaledAggregate_nearest
#print axioms NeutralFrohlichGram.normalizeAggregate_restore
#print axioms NeutralFrohlichGram.aggregate_zero_mass_profiles
#print axioms NeutralFrohlichGram.raw_aggregate_probe_bound

