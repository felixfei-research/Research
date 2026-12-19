import RobinCapsuleLift
import RobinCapsuleRawCap

open Filter Set Topology
open scoped BigOperators

noncomputable section
namespace RobinCapsule

variable {V W H K : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def combination {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ}
    (u : Fin k→U) (c : Fin k→ℝ) : U := ∑ j, c j • u j

def normalizedCoefficients {k : ℕ} (c : Fin k→ℝ) : Prop :=
  ∑ j, (c j)^2=1

theorem linear_combination_exact {U Z : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (L : U →ₗ[ℝ] Z) (u : Fin k→U) (c : Fin k→ℝ) :
    L (combination u c) = combination (fun j => L (u j)) c := by
  simp [combination]

structure PhysicalRayleigh (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) where
  mass : V→ℝ
  energy : V→ℝ
  value : ℝ
  modes : Fin k→V
  modeMass : ∀ c, normalizedCoefficients c → mass (combination modes c)=1
  modeEnergy : ∀ c, normalizedCoefficients c → energy (combination modes c)≤value
  minmax : ∀ U : Fin k→V, ∀ C : ℝ,
    (∀ c, normalizedCoefficients c → 0<mass (combination U c) ∧ energy (combination U c)≤C*mass (combination U c)) →
      value≤C

/-- Raw physical projection/lift relations for the fixed reference
interval and the common strip-plus-caps form chart.

The two readouts contain exact L² decompositions; weak strip and cap
bounds; seam trace and cap extension estimates; and the independent
unit transverse-mode information. They are stated for arbitrary
normalized sequences, not as an eigenvalue comparison or a
spectral convergence premise. -/
structure ThinCapsuleSpectralReadouts (d k : ℕ) (β : ℝ)
    (V W H K : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  diameter : ℝ
  thickness : ℕ → ℝ
  transverseShift : ℕ → ℝ
  capsule : ℕ→PhysicalRayleigh V k
  interval : PhysicalRayleigh W k
  profileProjection : ℕ→V →ₗ[ℝ] W
  exactModeLift : ℕ→W →ₗ[ℝ] V
  projectReadout : ∀ (r : ℕ→ℕ), Tendsto r atTop atTop → ∀ u : ℕ→V,
    (∀ n, (capsule (r n)).mass (u n)=1) →
    (∃ C, 0≤C ∧ ∀ n, (capsule (r n)).energy (u n)≤C) →
    ∃ P : ExactProjectedCapParts d β H K, (∀ n,
      P.base.profileMass n=interval.mass (profileProjection (r n) (u n)) ∧
      P.base.shifted n=(capsule (r n)).energy (u n) ∧
      P.base.profileAxial n+betaStar d β*((P.base.endpoint false n)^2+(P.base.endpoint true n)^2)
        =interval.energy (profileProjection (r n) (u n))) ∧
      (∀ n, P.base.ε n=thickness (r n) ∧ P.base.ℓ n=(diameter-2*thickness (r n))/diameter ∧
        P.κ n=thickness (r n)*transverseShift (r n))
  liftReadout : ∀ (r : ℕ→ℕ), Tendsto r atTop atTop → ∀ c : ℕ→Fin k→ℝ,
    (∀ n, normalizedCoefficients (c n)) →
    ∃ R : CapsuleFixedProfileLift d β H K, (∀ n,
      R.liftedMass n = (capsule (r n)).mass (exactModeLift (r n) (combination interval.modes (c n))) ∧
      R.liftedShifted n = (capsule (r n)).energy (exactModeLift (r n) (combination interval.modes (c n))) ∧
      R.profileAxial n+betaStar d β*((R.endpoint false n)^2+(R.endpoint true n)^2)
        = interval.energy (combination interval.modes (c n))) ∧
      (∀ n, R.ε n=thickness (r n) ∧ R.ℓ n=(diameter-2*thickness (r n))/diameter ∧
        R.κ n=thickness (r n)*transverseShift (r n))

theorem capsule_mode_upper (d k : ℕ) {β : ℝ}
    (A : ThinCapsuleSpectralReadouts d k β V W H K)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop, (A.capsule n).value ≤ A.interval.value+η := by
  classical
  let C := A.interval.value+η
  let pass := fun n c => 0<(A.capsule n).mass (A.exactModeLift n (combination A.interval.modes c)) ∧
    (A.capsule n).energy (A.exactModeLift n (combination A.interval.modes c))
      ≤ C*(A.capsule n).mass (A.exactModeLift n (combination A.interval.modes c))
  have hpass : ∀ᶠ n in atTop, ∀ c, normalizedCoefficients c → pass n c := by
    by_contra! h
    have hv : ∃ᶠ n in atTop, ∃ c, normalizedCoefficients c ∧ ¬pass n c := by
      rw [Filter.Frequently]
      simpa only [not_exists,not_and,not_not] using h
    choose r hr hc using frequently_atTop.mp hv
    choose c hcn hbad using hc
    have hrT : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => hr n) tendsto_id
    obtain ⟨L,hL,_⟩ := A.liftReadout r hrT c hcn
    obtain ⟨he,hm⟩ := lifted_profile_energy_error_zero L
    let e := fun n => L.liftedShifted n-
      (L.profileAxial n+betaStar d β*((L.endpoint false n)^2+(L.endpoint true n)^2))
    have hh : Tendsto (fun n => C*L.liftedMass n-(A.interval.value+e n)) atTop (𝓝 η) := by
      have h' := (hm.const_mul C).sub ((tendsto_const_nhds (x := A.interval.value)).add he)
      simpa only [e,C,mul_one,add_zero,add_sub_cancel_left] using h'
    obtain ⟨n,hn,hn'⟩ := ((hm.eventually_const_lt zero_lt_one).and
      (hh.eventually_const_lt hη)).exists
    apply hbad n
    change 0<_ ∧ _ ≤ _
    rw [← (hL n).1, ← (hL n).2.1]
    refine ⟨hn,?_⟩
    have hmode := A.interval.modeEnergy (c n) (hcn n)
    rw [← (hL n).2.2] at hmode
    dsimp [e] at hn'
    linarith
  filter_upwards [hpass] with n hn
  apply (A.capsule n).minmax (fun j => A.exactModeLift n (A.interval.modes j)) C
  intro c hc
  rw [← linear_combination_exact]
  exact hn c hc

theorem capsule_mode_lower (d k : ℕ) {β : ℝ} (hβ : 0<β)
    (A : ThinCapsuleSpectralReadouts d k β V W H K)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop, A.interval.value-η ≤ (A.capsule n).value := by
  classical
  by_contra! h
  let C := A.interval.value-η
  let L := A.interval.value-η/2
  have hv : ∃ᶠ n in atTop, (A.capsule n).value<C := by
    rw [Filter.Frequently]
    simpa only [C,not_lt] using h
  choose r hr hrC using frequently_atTop.mp hv
  have hrT : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => hr n) tendsto_id
  let pass := fun n c =>
    0<A.interval.mass (A.profileProjection (r n) (combination (A.capsule (r n)).modes c)) ∧
    A.interval.energy (A.profileProjection (r n) (combination (A.capsule (r n)).modes c))
      ≤ L*A.interval.mass (A.profileProjection (r n) (combination (A.capsule (r n)).modes c))
  have hpass : ∀ᶠ n in atTop, ∀ c, normalizedCoefficients c → pass n c := by
    by_contra! hc
    have hv' : ∃ᶠ n in atTop, ∃ c, normalizedCoefficients c ∧ ¬pass n c := by
      rw [Filter.Frequently]
      simpa only [not_exists,not_and,not_not] using hc
    choose s hs hsC using frequently_atTop.mp hv'
    choose c hcn hbad using hsC
    have hsT : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => hs n) tendsto_id
    let u := fun n => combination (A.capsule (r (s n))).modes (c n)
    have hu n : (A.capsule ((r ∘ s) n)).mass (u n)=1 :=
      (A.capsule (r (s n))).modeMass (c n) (hcn n)
    have huE n : (A.capsule ((r ∘ s) n)).energy (u n)≤C :=
      ((A.capsule (r (s n))).modeEnergy (c n) (hcn n)).trans (hrC (s n)).le
    obtain ⟨P,hP,_⟩ := A.projectReadout (r ∘ s) (hrT.comp hsT) u hu
      ⟨max C 0, le_max_right _ _, fun n => (huE n).trans (le_max_left _ _)⟩
    let R := P.projected hβ.le
    have hR (n : ℕ) :
        R.profileMass n=A.interval.mass (A.profileProjection ((r ∘ s) n) (u n)) ∧
        R.shifted n=(A.capsule ((r ∘ s) n)).energy (u n) ∧
        R.profileAxial n+betaStar d β*((R.endpoint false n)^2+(R.endpoint true n)^2)
          = A.interval.energy (A.profileProjection ((r ∘ s) n) (u n)) :=
      hP n
    obtain ⟨hm,e,he,hLower⟩ := projected_interval_lower_with_error hβ R
    have ht : Tendsto (fun n => L*R.profileMass n-(C+e n)) atTop (𝓝 (η/2)) := by
      have h' := (hm.const_mul L).sub ((tendsto_const_nhds (x := C)).add he)
      rw [mul_one,add_zero,show L-C=η/2 by dsimp [L,C]; ring] at h'
      exact h'
    have hp : 0<η/2 := by positivity
    obtain ⟨n,⟨hn,hn'⟩,hl⟩ := (((hm.eventually_const_lt zero_lt_one).and
      (ht.eventually_const_lt hp)).and hLower).exists
    apply hbad n
    change 0<A.interval.mass (A.profileProjection ((r ∘ s) n) (u n)) ∧
      A.interval.energy (A.profileProjection ((r ∘ s) n) (u n)) ≤
        L*A.interval.mass (A.profileProjection ((r ∘ s) n) (u n))
    rw [← (hR n).1, ← (hR n).2.2]
    rw [(hR n).2.1] at hl
    exact ⟨hn,by linarith [huE n]⟩
  obtain ⟨n,hn⟩ := hpass.exists
  have hle : A.interval.value≤L := by
    apply A.interval.minmax (fun j => A.profileProjection (r n) ((A.capsule (r n)).modes j)) L
    intro c hc
    rw [← linear_combination_exact]
    exact hn c hc
  dsimp [L] at hle
  linarith

theorem actual_thin_capsule_fixed_index_shifted_limit (d k : ℕ) {β : ℝ} (hβ : 0<β)
    (A : ThinCapsuleSpectralReadouts d k β V W H K) :
    Tendsto (fun n => (A.capsule n).value) atTop (𝓝 A.interval.value) := by
  apply Metric.tendsto_atTop.mpr
  intro η hη
  have hp : 0<η/2 := by positivity
  apply eventually_atTop.mp
  filter_upwards [capsule_mode_upper d k A _ hp,capsule_mode_lower d k hβ A _ hp] with n hU hL
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms actual_thin_capsule_fixed_index_shifted_limit
end RobinCapsule
