import RobinCapsuleProjection

open Filter Set Topology

noncomputable section
namespace RobinCapsule

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The physical weak form is decomposed into the orthogonal strip
profiles and the two scaled caps. Only the unit-cap Poincaré/trace
estimate and the actual strip transverse energy bound are inputs;
the cap energy estimate with its positive coefficient is derived. -/
structure ExactProjectedCapParts (d : ℕ) (β : ℝ) (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  base : ProjectionKinematics d β
  transverseRemainderGap : ℝ
  transverseRemainderGap_pos : 0<transverseRemainderGap
  κ : ℕ→ℝ
  κ_nonnegative : ∀ n, 0≤κ n
  κLimit : Tendsto κ atTop (𝓝 ((d+1 : ℕ)*β))
  poincareTrace : ℝ
  poincareTrace_nonneg : 0≤poincareTrace
  bulkUnit : H
  traceUnit : K
  unitBulk : ‖bulkUnit‖^2=capBulk d
  unitTrace : ‖traceUnit‖^2=(d+2 : ℕ)*capBulk d
  capGradientNorm : Bool→ℕ→ℝ
  capGradientNorm_nonnegative : ∀ j n, 0≤capGradientNorm j n
  gradientReadout : ∀ j n, base.capDerivative j n=(capGradientNorm j n)^2
  bulkError : Bool→ℕ→H
  traceError : Bool→ℕ→K
  bulkPoincare : ∀ j n, ‖bulkError j n‖≤poincareTrace*capGradientNorm j n
  seamPoincare : ∀ j n, ‖traceError j n‖≤poincareTrace*capGradientNorm j n
  smallShift : ∀ᶠ n in atTop, base.ε n*κ n*poincareTrace^2 ≤ 1/4
  capCoeffReadout : ∀ n, base.capCoeff n =
    β*‖traceUnit‖^2-κ n*‖bulkUnit‖^2-
      4*base.ε n*((β*‖traceUnit‖+κ n*‖bulkUnit‖)*poincareTrace)^2
  shiftedPieces : ∀ n,
    (base.profileAxial n+base.remainderAxial n)/base.ℓ n+
      transverseRemainderGap*base.remainderMass n/(base.ε n)^2+
      shiftedCapForm (base.ε n) β (κ n) (capGradientNorm false n)
        (base.capMean false n • bulkUnit+bulkError false n)
        (base.capMean false n • traceUnit+traceError false n)+
      shiftedCapForm (base.ε n) β (κ n) (capGradientNorm true n)
        (base.capMean true n • bulkUnit+bulkError true n)
        (base.capMean true n • traceUnit+traceError true n) ≤ base.shifted n

theorem exact_cap_parts_coercive {d : ℕ} {β : ℝ} (hβ : 0≤β)
    (P : ExactProjectedCapParts d β H K) :
    ∀ᶠ n in atTop,
      (P.base.profileAxial n+P.base.remainderAxial n)/P.base.ℓ n+
        P.transverseRemainderGap*P.base.remainderMass n/(P.base.ε n)^2+
        P.base.capCoeff n*((P.base.capMean false n)^2+(P.base.capMean true n)^2)+
        (P.base.capDerivative false n+P.base.capDerivative true n)/(2*P.base.ε n) ≤
        P.base.shifted n := by
  filter_upwards [P.smallShift] with n hn
  have h (j : Bool) := shifted_cap_from_seam_poincare (P.base.ε n) β (P.κ n)
    P.poincareTrace (P.capGradientNorm j n) (P.base.capMean j n)
    (P.base.εpos n) hβ (P.κ_nonnegative n) P.poincareTrace_nonneg
    (P.capGradientNorm_nonnegative j n) hn P.bulkUnit (P.bulkError j n)
    P.traceUnit (P.traceError j n) (P.bulkPoincare j n) (P.seamPoincare j n)
  dsimp at h
  rw [P.gradientReadout false,P.gradientReadout true,P.capCoeffReadout]
  have hh := P.shiftedPieces n
  simp only [add_div,mul_add] at hh ⊢
  linarith [hh,h false,h true]

theorem exact_cap_leading_from_transverse_limit {d : ℕ} {β : ℝ}
    (P : ExactProjectedCapParts d β H K) :
    Tendsto P.base.capCoeff atTop (𝓝 (β*capBulk d)) := by
  have h0 := transverse_cap_coefficient_limit β P.κ P.κLimit
  have h1 := (((tendsto_const_nhds (x := β*‖P.traceUnit‖)).add
    (P.κLimit.mul_const ‖P.bulkUnit‖)).mul_const P.poincareTrace).pow 2
  have he := (P.base.thin.const_mul 4).mul h1
  simp only [mul_zero,zero_mul] at he
  have hh := h0.sub he
  rw [sub_zero] at hh
  apply hh.congr
  intro n
  rw [P.capCoeffReadout,P.unitTrace,P.unitBulk]

def ExactProjectedCapParts.projected {d : ℕ} {β : ℝ} (hβ : 0≤β)
    (P : ExactProjectedCapParts d β H K) : ProjectedModeSequence d β where
  toProjectionKinematics := P.base
  capLeading := exact_cap_leading_from_transverse_limit P
  coerciveStrip := ⟨P.transverseRemainderGap,P.transverseRemainderGap_pos,exact_cap_parts_coercive hβ P⟩

#print axioms exact_cap_parts_coercive
end RobinCapsule
