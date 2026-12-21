import SteklovStripProfiles

/-!
Concrete Dirichlet-end modes, actual gradient and boundary integral pairings.
The energy is the planar Euclidean Dirichlet energy on (0,L)×(-h,h), in
iterated Lebesgue form.  The trace pairs the true horizontal sides.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

abbrev StripModeIndex := ℕ × Bool
abbrev PlanarTest := ℝ → ℝ → ℝ

def stripMode (L h : ℝ) (i : StripModeIndex) : PlanarTest := fun x y =>
  Real.sin (longfreq L i.1*x) * stripVertical (longfreq L i.1) h i.2 y

def stripModeDx (L h : ℝ) (i : StripModeIndex) : PlanarTest := fun x y =>
  (longfreq L i.1*Real.cos (longfreq L i.1*x)) * stripVertical (longfreq L i.1) h i.2 y

def stripModeDy (L h : ℝ) (i : StripModeIndex) : PlanarTest := fun x y =>
  Real.sin (longfreq L i.1*x) * stripVerticalDy (longfreq L i.1) h i.2 y

def stripModeEigen (L h : ℝ) (i : StripModeIndex) : ℝ := stripBranch (longfreq L i.1) h i.2

def stripTracePair (L h : ℝ) (u v : PlanarTest) : ℝ :=
  ∫ x in 0..L, u x h * v x h + u x (-h) * v x (-h)

def stripEnergyPair (L h : ℝ) (u v : PlanarTest) : ℝ :=
  ∫ x in 0..L, ∫ y in -h..h,
    deriv (fun t : ℝ => u t y) x * deriv (fun t : ℝ => v t y) x +
      deriv (u x) y * deriv (v x) y

def stripForm (L h t : ℝ) (u : PlanarTest) : ℝ :=
  stripEnergyPair L h u u - t * stripTracePair L h u u

theorem stripMode_left (L h : ℝ) (i : StripModeIndex) (y : ℝ) :
    stripMode L h i 0 y = 0 := by simp [stripMode]

theorem stripMode_right {L : ℝ} (hL : 0 < L) (h : ℝ) (i : StripModeIndex) (y : ℝ) :
    stripMode L h i L y = 0 := by
  rw [stripMode, sin_longfreq_right hL i.1,zero_mul]

theorem hasDerivAt_stripMode_x (L h : ℝ) (i : StripModeIndex) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => stripMode L h i t y) (stripModeDx L h i x y) x :=
  (hasDerivAt_freq_sin (longfreq L i.1) x).mul_const _

theorem hasDerivAt_stripMode_y (L h : ℝ) (i : StripModeIndex) (x y : ℝ) :
    HasDerivAt (stripMode L h i x) (stripModeDy L h i x y) y :=
  (hasDerivAt_stripVertical (longfreq L i.1) h i.2 y).const_mul _

theorem deriv_stripMode_x (L h : ℝ) (i : StripModeIndex) (x y : ℝ) :
    deriv (fun t : ℝ => stripMode L h i t y) x = stripModeDx L h i x y :=
  (hasDerivAt_stripMode_x L h i x y).deriv

theorem deriv_stripMode_y (L h : ℝ) (i : StripModeIndex) (x y : ℝ) :
    deriv (stripMode L h i x) y = stripModeDy L h i x y :=
  (hasDerivAt_stripMode_y L h i x y).deriv

theorem smooth_stripMode (L h : ℝ) (i : StripModeIndex) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => stripMode L h i z.1 z.2) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    ((stripVertical_smooth (longfreq L i.1) h i.2).comp contDiff_snd)

theorem continuous_stripMode_x (L h : ℝ) (i : StripModeIndex) (y : ℝ) :
    Continuous (fun x : ℝ => stripMode L h i x y) :=
  (continuous_freq_sin (longfreq L i.1)).mul continuous_const

theorem continuous_stripModeDx_x (L h : ℝ) (i : StripModeIndex) (y : ℝ) :
    Continuous (fun x : ℝ => stripModeDx L h i x y) :=
  (continuous_const.mul (continuous_freq_cos (longfreq L i.1))).mul continuous_const

theorem continuous_stripModeDy_x (L h : ℝ) (i : StripModeIndex) (y : ℝ) :
    Continuous (fun x : ℝ => stripModeDy L h i x y) :=
  (continuous_freq_sin (longfreq L i.1)).mul continuous_const

theorem continuous_stripModeDx_y (L h : ℝ) (i : StripModeIndex) (x : ℝ) :
    Continuous (stripModeDx L h i x) :=
  continuous_const.mul (stripVertical_continuous (longfreq L i.1) h i.2)

theorem continuous_stripModeDy_y (L h : ℝ) (i : StripModeIndex) (x : ℝ) :
    Continuous (stripModeDy L h i x) :=
  continuous_const.mul (stripVerticalDy_continuous (longfreq L i.1) h i.2)

theorem stripMode_trace_separated {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (i j : StripModeIndex) :
    stripTracePair L h (stripMode L h i) (stripMode L h j) =
      (∫ x in 0..L, Real.sin (longfreq L i.1*x)*Real.sin (longfreq L j.1*x)) *
        (1+paritySign i.2*paritySign j.2) := by
  unfold stripTracePair
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [stripMode,stripVertical_top (longfreq_positive hL i.1) hh,
    stripVertical_top (longfreq_positive hL j.1) hh,
    stripVertical_bottom (longfreq_positive hL i.1) hh,
    stripVertical_bottom (longfreq_positive hL j.1) hh]
  ring

theorem stripMode_trace_gram {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (i j : StripModeIndex) :
    stripTracePair L h (stripMode L h i) (stripMode L h j) = if i=j then L else 0 := by
  rw [stripMode_trace_separated hL hh, integral_longfreq_sin_gram hL i.1 j.1]
  rcases i with ⟨m,p⟩
  rcases j with ⟨n,r⟩
  by_cases e : m=n
  · subst n
    cases p <;> cases r <;> simp [paritySign] <;> ring
  · have ne : (m,p) ≠ (n,r) := fun he => e (congrArg Prod.fst he)
    simp [e,ne]

def modeLocalEnergy (L h : ℝ) (i j : StripModeIndex) (x y : ℝ) : ℝ :=
  stripModeDx L h i x y*stripModeDx L h j x y + stripModeDy L h i x y*stripModeDy L h j x y

theorem continuous_modeLocalEnergy_y (L h : ℝ) (i j : StripModeIndex) (x : ℝ) :
    Continuous (modeLocalEnergy L h i j x) :=
  ((continuous_stripModeDx_y L h i x).mul (continuous_stripModeDx_y L h j x)).add
    ((continuous_stripModeDy_y L h i x).mul (continuous_stripModeDy_y L h j x))

theorem verticalIntegral_modeLocalEnergy (L h : ℝ) (i j : StripModeIndex) (x : ℝ) :
    (∫ y in -h..h, modeLocalEnergy L h i j x y) =
      (Real.cos (longfreq L i.1*x)*Real.cos (longfreq L j.1*x)) *
        (longfreq L i.1*longfreq L j.1 *
          (∫ y in -h..h, stripVertical (longfreq L i.1) h i.2 y *
            stripVertical (longfreq L j.1) h j.2 y)) +
      (Real.sin (longfreq L i.1*x)*Real.sin (longfreq L j.1*x)) *
        (∫ y in -h..h, stripVerticalDy (longfreq L i.1) h i.2 y *
          stripVerticalDy (longfreq L j.1) h j.2 y) := by
  let q := longfreq L i.1
  let r := longfreq L j.1
  let c (x : ℝ) := Real.cos (q*x)*Real.cos (r*x)
  let s (x : ℝ) := Real.sin (q*x)*Real.sin (r*x)
  let a (y : ℝ) := stripVertical q h i.2 y * stripVertical r h j.2 y
  let b (y : ℝ) := stripVerticalDy q h i.2 y * stripVerticalDy r h j.2 y
  have ha : Continuous a := (stripVertical_continuous q h i.2).mul (stripVertical_continuous r h j.2)
  have hb : Continuous b := (stripVerticalDy_continuous q h i.2).mul (stripVerticalDy_continuous r h j.2)
  change (∫ y in -h..h, modeLocalEnergy L h i j x y) =
    c x*(q*r*(∫ y in -h..h,a y)) + s x*(∫ y in -h..h,b y)
  calc
    _ = ∫ y in -h..h, (c x*(q*r))*a y + s x*b y := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [modeLocalEnergy,stripModeDx,stripModeDy,a,b,c,s,q,r]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((continuous_const.mul ha).intervalIntegrable (-h) h)
        ((continuous_const.mul hb).intervalIntegrable (-h) h),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      ring

theorem continuous_verticalIntegral_modeLocalEnergy (L h : ℝ) (i j : StripModeIndex) :
    Continuous (fun x : ℝ => ∫ y in -h..h, modeLocalEnergy L h i j x y) := by
  simp_rw [verticalIntegral_modeLocalEnergy]
  exact (((continuous_freq_cos (longfreq L i.1)).mul
      (continuous_freq_cos (longfreq L j.1))).mul continuous_const).add
    (((continuous_freq_sin (longfreq L i.1)).mul
      (continuous_freq_sin (longfreq L j.1))).mul continuous_const)

theorem stripMode_energy_eq_integral_density (L h : ℝ) (i j : StripModeIndex) :
    stripEnergyPair L h (stripMode L h i) (stripMode L h j) =
      ∫ x in 0..L, ∫ y in -h..h, modeLocalEnergy L h i j x y := by
  simp only [stripEnergyPair,modeLocalEnergy,deriv_stripMode_x,deriv_stripMode_y]

theorem stripMode_energy_separated (L h : ℝ) (i j : StripModeIndex) :
    stripEnergyPair L h (stripMode L h i) (stripMode L h j) =
      (∫ x in 0..L, Real.cos (longfreq L i.1*x)*Real.cos (longfreq L j.1*x)) *
        (longfreq L i.1*longfreq L j.1 *
          (∫ y in -h..h, stripVertical (longfreq L i.1) h i.2 y *
            stripVertical (longfreq L j.1) h j.2 y)) +
      (∫ x in 0..L, Real.sin (longfreq L i.1*x)*Real.sin (longfreq L j.1*x)) *
        (∫ y in -h..h, stripVerticalDy (longfreq L i.1) h i.2 y *
          stripVerticalDy (longfreq L j.1) h j.2 y) := by
  let q := longfreq L i.1
  let r := longfreq L j.1
  let c (x : ℝ) := Real.cos (q*x)*Real.cos (r*x)
  let s (x : ℝ) := Real.sin (q*x)*Real.sin (r*x)
  let a (y : ℝ) := stripVertical q h i.2 y * stripVertical r h j.2 y
  let b (y : ℝ) := stripVerticalDy q h i.2 y * stripVerticalDy r h j.2 y
  have hc : Continuous c := (continuous_freq_cos q).mul (continuous_freq_cos r)
  have hs : Continuous s := (continuous_freq_sin q).mul (continuous_freq_sin r)
  change stripEnergyPair L h (stripMode L h i) (stripMode L h j) =
    (∫ x in 0..L,c x) * (q*r*(∫ y in -h..h,a y)) +
    (∫ x in 0..L,s x) * (∫ y in -h..h,b y)
  calc
    _ = ∫ x in 0..L, c x * (q*r*(∫ y in -h..h,a y)) + s x * (∫ y in -h..h,b y) := by
      rw [stripMode_energy_eq_integral_density]
      apply intervalIntegral.integral_congr
      intro x _
      exact verticalIntegral_modeLocalEnergy L h i j x
    _ = _ := by
      rw [intervalIntegral.integral_add
        ((hc.mul continuous_const).intervalIntegrable 0 L)
        ((hs.mul continuous_const).intervalIntegrable 0 L),
        intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]

theorem stripMode_energy_eq_branch_mul_trace {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (i j : StripModeIndex) :
    stripEnergyPair L h (stripMode L h i) (stripMode L h j) =
      stripModeEigen L h i * stripTracePair L h (stripMode L h i) (stripMode L h j) := by
  rw [stripMode_energy_separated, stripMode_trace_separated hL hh,
    integral_longfreq_cos_gram hL i.1 j.1,integral_longfreq_sin_gram hL i.1 j.1]
  rcases i with ⟨m,p⟩
  rcases j with ⟨n,r⟩
  by_cases e : m=n
  · subst n
    let q := longfreq L m
    have hgreen := stripVertical_green (longfreq_positive hL m) hh p r
    have a : Continuous (fun y : ℝ => q^2*(stripVertical q h p y * stripVertical q h r y)) :=
      continuous_const.mul ((stripVertical_continuous q h p).mul (stripVertical_continuous q h r))
    have b : Continuous (fun y : ℝ => stripVerticalDy q h p y * stripVerticalDy q h r y) :=
      (stripVerticalDy_continuous q h p).mul (stripVerticalDy_continuous q h r)
    change (∫ y in -h..h, q^2*(stripVertical q h p y*stripVertical q h r y) +
      stripVerticalDy q h p y*stripVerticalDy q h r y) =
      stripBranch q h p * (1+paritySign p*paritySign r) at hgreen
    rw [intervalIntegral.integral_add (a.intervalIntegrable (-h) h) (b.intervalIntegrable (-h) h),
      intervalIntegral.integral_const_mul] at hgreen
    simp only [if_pos rfl]
    change L/2 * (q*q*(∫ y in -h..h,stripVertical q h p y*stripVertical q h r y)) +
      L/2 * (∫ y in -h..h,stripVerticalDy q h p y*stripVerticalDy q h r y) =
      stripBranch q h p * (L/2*(1+paritySign p*paritySign r))
    calc
      _ = L/2 * (q^2*(∫ y in -h..h,stripVertical q h p y*stripVertical q h r y) +
          (∫ y in -h..h,stripVerticalDy q h p y*stripVerticalDy q h r y)) := by ring
      _ = _ := by rw [hgreen]; ring
  · simp [e]

theorem stripMode_energy_gram {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (i j : StripModeIndex) :
    stripEnergyPair L h (stripMode L h i) (stripMode L h j) =
      if i=j then stripModeEigen L h i * L else 0 := by
  rw [stripMode_energy_eq_branch_mul_trace hL hh,stripMode_trace_gram hL hh]
  split <;> simp_all

#print axioms stripMode_trace_gram
#print axioms stripMode_energy_gram

end SharpSteklov
