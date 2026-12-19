import RobinCapsuleDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RobinCapsuleMinmax
import RobinLength

open MeasureTheory Set Filter Topology Metric

noncomputable section
namespace RobinCapsule

variable {V W H K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def intervalDomain (D : ℝ) : Set ℝ := Ioo (-(D/2)) (D/2)

/-- Here the paper's cross-section dimension is the cardinality,
not the zero-based index in `CrossSection`. -/
def crossDimension (d : ℕ) := Fintype.card (Fin (d+1))

def stripChart (d : ℕ) (D ε : ℝ) (z : ℝ × CrossSection d) : Ambient d :=
  (splitCoordinates d).symm (((D-2*ε)/D)*z.1, ε • z.2)

def unitStrip (d : ℕ) (D : ℝ) : Set (ℝ × CrossSection d) :=
  intervalDomain D ×ˢ ball (0 : CrossSection d) 1

def physicalStrip (d : ℕ) (D ε : ℝ) :=
  stripChart d D ε '' unitStrip d D

theorem strip_chart_jacobian {d : ℕ} {D ε : ℝ} (hε : 0<ε)
    (hℓ : 0<(D-2*ε)/D) (f : Ambient d→ℝ) :
    (∫ z in physicalStrip d D ε, f z) =
      (((D-2*ε)/D) * ε^(crossDimension d)) *
      (∫ z in unitStrip d D, f (stripChart d D ε z) ∂((volume : Measure ℝ).prod volume)) := by
  let ℓ := (D-2*ε)/D
  change 0 < ℓ at hℓ
  let P := (volume : Measure ℝ).prod (volume : Measure (CrossSection d))
  let a := fun x : ℝ => ℓ • x
  let b := fun x : CrossSection d => ε • x
  let e₁ := (LinearEquiv.smulOfNeZero ℝ ℝ ℓ hℓ.ne').toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let e₂ := (LinearEquiv.smulOfNeZero ℝ (CrossSection d) ε hε.ne').toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let e := (e₁.prodCongr e₂).trans (splitCoordinates d).symm
  have he : (e : _→_) = stripChart d D ε := rfl
  have ha : Measure.map a volume = ENNReal.ofReal ℓ⁻¹ • (volume : Measure ℝ) := by
    simpa [a,Module.finrank_self,abs_of_pos (inv_pos.mpr hℓ)] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) hℓ.ne')
  have hb : Measure.map b volume = ENNReal.ofReal (ε^crossDimension d)⁻¹ • (volume : Measure (CrossSection d)) := by
    simpa [b,finrank_euclideanSpace,crossDimension,abs_of_pos (inv_pos.mpr (pow_pos hε _))] using
      (Measure.map_addHaar_smul (volume : Measure (CrossSection d)) hε.ne')
  have hma : Measurable a := e₁.measurable
  have hmb : Measurable b := e₂.measurable
  have hp : Measure.map (Prod.map a b) P =
      (ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal (ε^crossDimension d)⁻¹) • P := by
    rw [← Measure.map_prod_map volume volume hma hmb,
      ha,hb,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have hs := ((splitCoordinates_preserves d).symm (splitCoordinates d)).map_eq
  change Measure.map (splitCoordinates d).symm P = (volume : Measure (Ambient d)) at hs
  have hfull : Measure.map (stripChart d D ε) P =
      (ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal (ε^crossDimension d)⁻¹) • (volume : Measure (Ambient d)) := by
    rw [←he]
    change Measure.map ((splitCoordinates d).symm ∘ Prod.map a b) P = _
    rw [←Measure.map_map (splitCoordinates d).symm.measurable (hma.prodMap hmb),
      hp,Measure.map_smul,hs]
  have hh := e.measurableEmbedding.setIntegral_map (μ := P) f (physicalStrip d D ε)
  rw [he,hfull,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le _)),
    physicalStrip,Set.preimage_image_eq _ (he ▸ e.injective)] at hh
  change _ = (ℓ * ε^crossDimension d) * _
  change (ℓ⁻¹ * (ε^crossDimension d)⁻¹) *
    (∫ z in physicalStrip d D ε, f z) = _ at hh
  rw [←hh]
  field_simp [hℓ.ne',hε.ne']

theorem strip_mode_product_integral {d : ℕ} (D : ℝ) (profile : ℝ→ℝ)
    (mode : CrossSection d→ℝ) (f : ℝ × CrossSection d→ℝ)
    (hn : (∫ t in ball (0 : CrossSection d) 1, mode t ^ 2)=1)
    (hf : ∀ z ∈ unitStrip d D, f z=profile z.1 * mode z.2) :
    (∫ z in unitStrip d D, f z ^ 2 ∂((volume : Measure ℝ).prod volume)) =
      ∫ x in intervalDomain D, profile x ^ 2 := by
  calc
    _ = ∫ z in unitStrip d D, profile z.1 ^ 2 * mode z.2 ^ 2 ∂((volume : Measure ℝ).prod volume) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_ball)
      intro z hz
      change f z ^ 2 = profile z.1 ^ 2 * mode z.2 ^ 2
      rw [hf z hz, mul_pow]
    _ = _ := by
      rw [unitStrip, setIntegral_prod_mul (fun x => profile x ^ 2) (fun t => mode t ^ 2), hn, mul_one]

/-- Actual weak-gradient and boundary trace readouts on the fixed
diameter capsule, and on its one-dimensional effective interval. -/
structure ActualCapsuleIndexedForms (d k : ℕ) (β : ℝ)
    (V W H K : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  comparison : ThinCapsuleSpectralReadouts d k β V W H K
  halfWidth : ∀ n, 0<comparison.thickness n ∧ comparison.thickness n≤comparison.diameter/2
  actualThin : Tendsto comparison.thickness atTop (𝓝 0)
  capsuleValue : ℕ→V→Ambient d→ℝ
  weakGradientNormSq : ℕ→V→Ambient d→ℝ
  capsuleTrace : ℕ→V→Ambient d→ℝ
  capsuleSurface : ℕ→Measure (Ambient d)
  scalarProfile : W→ℝ→ℝ
  scalarProfileDerivative : W→ℝ→ℝ
  transverseMode : ℕ → CrossSection d → ℝ
  transverseModeNorm : ∀ n, (∫ t in ball (0 : CrossSection d) 1, transverseMode n t ^ 2)=1
  projectionFormula : ∀ n u x, x ∈ intervalDomain comparison.diameter →
    scalarProfile (comparison.profileProjection n u) x =
      ∫ t in ball (0 : CrossSection d) 1, transverseMode n t *
        capsuleValue n u ((splitCoordinates d).symm
          (((comparison.diameter-2*comparison.thickness n)/comparison.diameter)*x,
            comparison.thickness n • t))
  liftOnStrip : ∀ n u x t, x∈intervalDomain comparison.diameter → t∈ball (0 : CrossSection d) 1 →
    capsuleValue n (comparison.exactModeLift n u) ((splitCoordinates d).symm
      (((comparison.diameter-2*comparison.thickness n)/comparison.diameter)*x,
        comparison.thickness n • t)) = scalarProfile u x * transverseMode n t
  liftOnCaps : ∀ n u (side : Bool) (z : CrossSection d × ℝ), z∈halfUnitBall d →
    capsuleValue n (comparison.exactModeLift n u) ((splitCoordinates d).symm
      ((if side then (1:ℝ) else -1) *
        ((comparison.diameter/2-comparison.thickness n)+comparison.thickness n*z.2),
        comparison.thickness n • z.1)) =
      scalarProfile u ((if side then (1:ℝ) else -1)*(comparison.diameter/2))*transverseMode n z.1
  unitBallGround : ℝ→ℝ
  transverseShiftScale : ∀ n, comparison.transverseShift n =
    unitBallGround (comparison.thickness n * β) / (comparison.thickness n)^2
  strictHalfWidth : ∀ n, comparison.thickness n < comparison.diameter/2
  massReadout : ∀ n u, (comparison.capsule n).mass u =
    (comparison.thickness n)^(-(crossDimension d : ℤ)) *
      (∫ z in actualCapsule d comparison.diameter (comparison.thickness n), capsuleValue n u z ^ 2)
  shiftedReadout : ∀ n u, (comparison.capsule n).energy u =
    (comparison.thickness n)^(-(crossDimension d : ℤ)) *
      ((∫ z in actualCapsule d comparison.diameter (comparison.thickness n), weakGradientNormSq n u z)+
        β*(∫ z, capsuleTrace n u z ^ 2 ∂capsuleSurface n)) -
      comparison.transverseShift n * (comparison.capsule n).mass u
  intervalMass : ∀ u, comparison.interval.mass u =
    ∫ x in intervalDomain comparison.diameter, scalarProfile u x ^ 2
  intervalEnergy : ∀ u, comparison.interval.energy u =
    (∫ x in intervalDomain comparison.diameter, scalarProfileDerivative u x ^ 2) +
      betaStar d β * ((scalarProfile u (-(comparison.diameter/2)))^2+
        (scalarProfile u (comparison.diameter/2))^2)

theorem physical_lift_normalized_strip_mass {d k : ℕ} {β : ℝ}
    (A : ActualCapsuleIndexedForms d k β V W H K) (n : ℕ) (u : W) :
    (A.comparison.thickness n)^(-(crossDimension d : ℤ)) *
      (∫ z in physicalStrip d A.comparison.diameter (A.comparison.thickness n),
        A.capsuleValue n (A.comparison.exactModeLift n u) z ^ 2) =
    ((A.comparison.diameter-2*A.comparison.thickness n)/A.comparison.diameter) *
      A.comparison.interval.mass u := by
  have hD : 0<A.comparison.diameter := by linarith [(A.halfWidth n).1, A.strictHalfWidth n]
  have hℓ : 0<(A.comparison.diameter-2*A.comparison.thickness n)/A.comparison.diameter :=
    div_pos (by linarith [A.strictHalfWidth n]) hD
  rw [strip_chart_jacobian (A.halfWidth n).1 hℓ, A.intervalMass,
    strip_mode_product_integral _ (A.scalarProfile u) (A.transverseMode n) _
      (A.transverseModeNorm n)]
  · rw [zpow_neg, zpow_natCast]
    have hn : (A.comparison.thickness n)^(crossDimension d) ≠ 0 :=
      pow_ne_zero _ (A.halfWidth n).1.ne'
    field_simp
  · intro z hz
    exact A.liftOnStrip n u z.1 z.2 hz.1 hz.2

#print axioms physical_lift_normalized_strip_mass

def originalCapsuleRobinValue {d k : ℕ} {β : ℝ}
    (A : ActualCapsuleIndexedForms d k β V W H K) (n : ℕ) : ℝ :=
  (A.comparison.capsule n).value+A.comparison.transverseShift n

theorem original_capsule_eq_one {d k : ℕ} {β : ℝ} (hβ : 0<β)
    (A : ActualCapsuleIndexedForms d k β V W H K) :
    (∀ n, Metric.diam (actualCapsule d A.comparison.diameter (A.comparison.thickness n)) =
      A.comparison.diameter) ∧
    Tendsto (fun n => originalCapsuleRobinValue A n-A.comparison.transverseShift n)
      atTop (𝓝 A.comparison.interval.value) ∧
    betaStar d β = β*volumeBall d/(2*omegaCross d) := by
  refine ⟨fun n => actual_capsule_fixed_diameter d (A.halfWidth n).1 (A.halfWidth n).2, ?_,
    (effective_parameter_smaller hβ).2.2⟩
  simpa only [originalCapsuleRobinValue,add_sub_cancel_right] using
    actual_thin_capsule_fixed_index_shifted_limit d k hβ A.comparison

/-- The precise compatibility of the two indices: one actual capsule
family, one transverse subtraction, and the same diameter's interval
with the effective parameter. The last two identities are the usual
weak interval graph/classical eigenvalue identification. -/
structure TwoCapsuleIndices (d : ℕ) (β : ℝ) (V W H K : Type*)
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  first : ActualCapsuleIndexedForms d 1 β V W H K
  second : ActualCapsuleIndexedForms d 2 β V W H K
  commonDiameter : first.comparison.diameter=second.comparison.diameter
  commonThickness : first.comparison.thickness=second.comparison.thickness
  commonShift : first.comparison.transverseShift=second.comparison.transverseShift
  sameMassEnergy : ∀ n u,
    (first.comparison.capsule n).mass u=(second.comparison.capsule n).mass u ∧
      (first.comparison.capsule n).energy u=(second.comparison.capsule n).energy u
  firstInterval : first.comparison.interval.value =
    RobinInterval.intervalGround first.comparison.diameter (betaStar d β)
  secondInterval : second.comparison.interval.value =
    RobinInterval.intervalFirstExcited first.comparison.diameter (betaStar d β)

theorem original_thin_capsule_strict_interval_reversal {d : ℕ} {β : ℝ}
    (hβ : 0<β) (A : TwoCapsuleIndices d β V W H K) :
    Tendsto (fun n => originalCapsuleRobinValue A.second n-originalCapsuleRobinValue A.first n)
      atTop (𝓝 (RobinInterval.actualIntervalGap A.first.comparison.diameter (betaStar d β))) ∧
    ∀ᶠ n in atTop, originalCapsuleRobinValue A.second n-originalCapsuleRobinValue A.first n <
      RobinInterval.actualIntervalGap A.first.comparison.diameter β := by
  have hE₁ := (original_capsule_eq_one hβ A.first).2.1
  have hE₂ := (original_capsule_eq_one hβ A.second).2.1
  have ht := hE₂.sub hE₁
  rw [A.firstInterval,A.secondInterval] at ht
  have ht' : Tendsto (fun n => originalCapsuleRobinValue A.second n-originalCapsuleRobinValue A.first n)
      atTop (𝓝 (RobinInterval.actualIntervalGap A.first.comparison.diameter (betaStar d β))) := by
    apply ht.congr
    intro n
    simp only [A.commonShift]
    ring
  refine ⟨ht', ht'.eventually_lt_const ?_⟩
  have hD : 0<A.first.comparison.diameter := by
    have h := A.first.halfWidth 0
    linarith [h.1,h.2]
  obtain ⟨hp,hlt,_⟩ := effective_parameter_smaller (d := d) hβ
  exact (RobinInterval.actual_interval_gap_increasing hD) hp.le hβ.le hlt

#print axioms original_capsule_eq_one
#print axioms original_thin_capsule_strict_interval_reversal

/-- Eq. (1) as a genuine positive-thickness filter limit. The same
physical spectral values and transverse shift are used down every
sequence, with the fixed effective interval branch. -/
theorem original_capsule_equation_one_thickness_filter
    {d k : ℕ} {β : ℝ} (hβ : 0<β)
    (D : ℝ) (rawEigenvalue unitBallGround : ℝ→ℝ) (effectiveIntervalValue : ℝ)
    (physicalReadouts : ∀ r : ℕ→ℝ, Tendsto r atTop (𝓝[>] 0) →
      ∃ A : ActualCapsuleIndexedForms d k β V W H K,
        A.comparison.diameter = D ∧ A.unitBallGround = unitBallGround ∧
        A.comparison.interval.value = effectiveIntervalValue ∧
        ∀ᶠ n in atTop, A.comparison.thickness n=r n ∧
          originalCapsuleRobinValue A n=rawEigenvalue (r n)) :
    Tendsto (fun ε => rawEigenvalue ε-unitBallGround (ε*β)/ε^2) (𝓝[>] 0) (𝓝 effectiveIntervalValue) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  obtain ⟨A,hD,hBall,hA,hR⟩ := physicalReadouts r hr
  have ht := (original_capsule_eq_one hβ A).2.1
  rw [hA] at ht
  apply ht.congr'
  filter_upwards [hR] with n hn
  simp [hn.2, A.transverseShiftScale, hn.1, hBall]

#print axioms original_capsule_equation_one_thickness_filter
end RobinCapsule
