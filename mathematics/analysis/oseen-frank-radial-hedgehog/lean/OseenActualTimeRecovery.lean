import OseenActualTaperBounds
import Mathlib.MeasureTheory.Integral.ExpDecay

open Real Set MeasureTheory intervalIntegral Filter
open scoped Topology
noncomputable section
namespace OseenRecovery

def timeWeight (t : ℝ) := Real.exp (-t)
def timeIntegral (f : ℝ→ℝ) := ∫ t in Ioi (0:ℝ),timeWeight t*f t

theorem timeWeight_integrable : IntegrableOn timeWeight (Ioi (0:ℝ)) volume := by
  simpa [timeWeight] using exp_neg_integrableOn_Ioi (0:ℝ) (by norm_num : 0<(1:ℝ))

theorem timeWeight_total : ∫ t in Ioi (0:ℝ), timeWeight t = 1 := by
  have hderiv (x : ℝ) : HasDerivAt (fun t => -Real.exp (-t)) (timeWeight x) x := by
    simpa [timeWeight] using ((hasDerivAt_id x).neg.exp).neg
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 (0:ℝ)) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) timeWeight_integrable hlim
  simpa using h

theorem timeIntegral_affine (f : ℝ→ℝ) (W E : ℝ)
    (hf : IntegrableOn (fun t => timeWeight t*f t) (Ioi (0:ℝ)) volume) :
    timeIntegral (fun t => W*f t+E) = W*timeIntegral f+E := by
  unfold timeIntegral
  have h1 : IntegrableOn (fun t => W*(timeWeight t*f t)) (Ioi (0:ℝ)) volume := hf.const_mul W
  have h2 : IntegrableOn (fun t => E*timeWeight t) (Ioi (0:ℝ)) volume := timeWeight_integrable.const_mul E
  calc
    _ = ∫ t in Ioi (0:ℝ), W*(timeWeight t*f t)+E*timeWeight t := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by ring)
    _ = _ := by
      rw [MeasureTheory.integral_add h1 h2,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,timeWeight_total]
      ring

theorem timeIntegral_mono_affine (f g : ℝ→ℝ) (W E : ℝ)
    (hf : IntegrableOn (fun t => timeWeight t*f t) (Ioi (0:ℝ)) volume)
    (hg : IntegrableOn (fun t => timeWeight t*g t) (Ioi (0:ℝ)) volume)
    (h : ∀ t>0, g t ≤ W*f t+E) :
    timeIntegral g ≤ W*timeIntegral f+E := by
  rw [← timeIntegral_affine f W E hf]
  unfold timeIntegral
  have h1 : IntegrableOn (fun t => W*(timeWeight t*f t)) (Ioi (0:ℝ)) volume := hf.const_mul W
  have h2 : IntegrableOn (fun t => E*timeWeight t) (Ioi (0:ℝ)) volume := timeWeight_integrable.const_mul E
  have hreg : IntegrableOn (fun t => timeWeight t*(W*f t+E)) (Ioi (0:ℝ)) volume := by
    have he : (fun t => timeWeight t*(W*f t+E)) =
        (fun t => W*(timeWeight t*f t))+(fun t => E*timeWeight t) := by
      funext t; simp; ring
    rw [he]
    exact h1.add h2
  apply integral_mono_ae hg hreg
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le

structure TimeData where
  a : ℝ→ℝ
  d : ℝ→ℝ
  b : ℝ→ℝ
  bp : ℝ→ℝ

def flatJ (T : TimeData) := timeIntegral (fun t => flatMean (T.a t) (T.d t) (T.b t))
def coreWeight (l r : ℝ) := ∫ θ in l..r,Real.sin θ
def timedAngular (T : TimeData) (h hp : ℝ→ℝ) (N θ0 l r t : ℝ) :=
  ∫ θ in l..r, angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ
def physicalAngularEnergy (T : TimeData) (h hp : ℝ→ℝ) (N θ0 l r : ℝ) :=
  timeIntegral (timedAngular T h hp N θ0 l r)

-- Exact double integral in the spherical coordinates, with the energy
-- recovery margins retained and the time integration over (0,∞).
theorem finiteFrequencyEnergyUpper (T : TimeData) (h hp : ℝ→ℝ)
    (N θ0 l0 l r r0 C η K0 : ℝ)
    (hN:0<N) (hK0:0≤K0) (hη:0≤η) (hl0:l0≤l) (hlr:l≤r) (hr0:r≤r0)
    (hTime : ∀ t>0, |T.a t|≤K0 ∧ |T.d t|≤K0 ∧ |T.b t|≤K0)
    (hs : ∀ θ∈Icc l0 r0, 0≤Real.sin θ)
    (hh : ∀ θ∈Icc l0 r0,|h θ|≤1)
    (hcore : ∀ θ∈Icc l r,h θ=1)
    (hc : ∀ θ∈Icc l0 r0, |Real.cos θ/Real.sin θ|≤1)
    (hC : ∀ θ∈Icc l r,8*(Real.cos θ/Real.sin θ)^2≤C)
    (herr : ∀ t>0, ∀ θ∈Icc l0 r0,
      |excess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ) N⁻¹ -
       (flatExcess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ)+
        curvature (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 θ))|≤η)
    (hInt : ∀ t>0, IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0) volume l0 l ∧
      IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0) volume l r ∧
      IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0) volume r r0)
    (hflatInt : IntegrableOn (fun t => timeWeight t*flatMean (T.a t) (T.d t) (T.b t)) (Ioi (0:ℝ)) volume)
    (hengInt : IntegrableOn (fun t => timeWeight t*timedAngular T h hp N θ0 l0 r0 t) (Ioi (0:ℝ)) volume) :
    physicalAngularEnergy T h hp N θ0 l0 r0 ≤
      coreWeight l r*(flatJ T+C+η) + (2*flatBound K0*(2*Real.pi)/N)*(2+|r-l|) +
        (flatBound K0+8+η)*((l-l0)+(r0-r)) := by
  let W := coreWeight l r
  let E := W*(C+η)+(2*flatBound K0*(2*Real.pi)/N)*(2+|r-l|)+(flatBound K0+8+η)*((l-l0)+(r0-r))
  have hpt : ∀ t>0,timedAngular T h hp N θ0 l0 r0 t ≤
      W*flatMean (T.a t) (T.d t) (T.b t)+E := by
    intro t ht
    obtain ⟨ha,hd,hb⟩ := hTime t ht
    obtain ⟨hi1,hi2,hi3⟩ := hInt t ht
    have hsub1 : Icc l0 l ⊆ Icc l0 r0 := fun _ hx => ⟨hx.1,hx.2.trans (hlr.trans hr0)⟩
    have hsub2 : Icc l r ⊆ Icc l0 r0 := fun _ hx => ⟨hl0.trans hx.1,hx.2.trans hr0⟩
    have hsub3 : Icc r r0 ⊆ Icc l0 r0 := fun _ hx => ⟨(hl0.trans hlr).trans hx.1,hx.2⟩
    have h1 := angularTransitionUpper h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 l0 l η K0 hK0 hη hl0 ha hd hb
      (fun θ ht => hs θ (hsub1 ht)) (fun θ ht => hh θ (hsub1 ht)) (fun θ ht => hc θ (hsub1 ht))
      (fun θ hθ => herr t ht θ (hsub1 hθ)) hi1
    have h2 := angularCoreUpper h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 l r C η K0 hN hK0 hlr ha hd hb
      (fun θ ht => hs θ (hsub2 ht)) hcore hC (fun θ hθ => herr t ht θ (hsub2 hθ)) hi2
    have h3 := angularTransitionUpper h hp (T.a t) (T.d t) (T.b t) (T.bp t) N θ0 r r0 η K0 hK0 hη hr0 ha hd hb
      (fun θ ht => hs θ (hsub3 ht)) (fun θ ht => hh θ (hsub3 ht)) (fun θ ht => hc θ (hsub3 ht))
      (fun θ hθ => herr t ht θ (hsub3 hθ)) hi3
    have h12 := integral_add_adjacent_intervals hi1 hi2
    have h123 := integral_add_adjacent_intervals (hi1.trans hi2) hi3
    unfold timedAngular
    rw [←h123,←h12]
    dsimp [W,E,coreWeight]
    nlinarith only [h1,h2,h3]
  have h := timeIntegral_mono_affine (fun t => flatMean (T.a t) (T.d t) (T.b t)) (timedAngular T h hp N θ0 l0 r0) W E hflatInt hengInt hpt
  unfold physicalAngularEnergy flatJ
  dsimp [W,E] at *
  nlinarith only [h]

#print axioms timeWeight_total
#print axioms finiteFrequencyEnergyUpper
end OseenRecovery
