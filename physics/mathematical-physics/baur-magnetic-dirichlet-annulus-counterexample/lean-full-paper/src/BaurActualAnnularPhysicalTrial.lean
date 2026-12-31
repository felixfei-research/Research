import BaurActualAnnularRadialGain
import BaurGeneralAnnularEndpoint
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 2000000

def baurLiteralFamily (n:ℕ) (B:ℝ) (hB:0<B) {β α:ℝ}
    (F:BaurLiteralModes n (β+α)) (hα:0<α) (hsmall:α≤1/2) (hu:1≤β+α) :
    ActualGenericRadialFamily n (actualRadius B α) (actualRadius B (β+α)) where
  seam i:=actualRadius B (actualGeneralCutoffSeam i α)
  profile i:=actualGeneralCompactRadial B hB i α (β+α) (F.value i)
    (F.mode i).toActualRegularRadialEigen hα hsmall hu

theorem baur_literal_family_mass_energy (n:ℕ) (B:ℝ) (hB:0<B) {β α:ℝ}
    (F:BaurLiteralModes n (β+α)) (hα:0<α) (hsmall:α≤1/2) (hu:1≤β+α) (i:Fin n):
    let A:=baurLiteralFamily n B hB F hα hsmall hu
    let N:=actualGeneralTrialN i α (β+α) (F.value i) (F.mode i).toActualRegularRadialEigen
    let Q:=actualGeneralTrialQ i α (β+α) (F.value i) (F.mode i).toActualRegularRadialEigen
    actualGenericFamilyMass A i=2*Real.pi*((2/B)^(i:ℕ)/B)*N ∧
    actualGenericFamilyEnergy B A i=2*Real.pi*((2/B)^(i:ℕ)/B)*(B*N+2*B*Q) := by
  exact actual_general_plane_mass_energy B hB i α (β+α) (F.value i) (F.mode i).toActualRegularRadialEigen hα hsmall hu

theorem baur_actual_annular_physical_family (n:ℕ) (hn:3≤n) (B:ℝ) (hB:0<B) {β:ℝ}
    (hβ:(n:ℝ)≤β) (E:BaurLiteralModes n β) (t:Fin n) (ht:t.val=n-1):
    ∀ᶠ α in 𝓝[>] (0:ℝ),∃ (A:ActualGenericRadialFamily n (actualRadius B α) (actualRadius B (β+α))),
      0<α ∧ (∀ i,0<actualGenericFamilyMass A i) ∧
      (∀ i,actualGenericFamilyEnergy B A i<(B+2*B*E.value t)*actualGenericFamilyMass A i) := by
  have hβ3 : 3≤β := (show (3:ℝ)≤n by exact_mod_cast hn).trans hβ
  have hαhalf : ∀ᶠ α in 𝓝[>] (0:ℝ),α<1/2 :=
    (show Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hαhalf,baur_actual_annular_radial_gain n hn hβ E t ht]
    with α (hα:0<α) hsmall hTrial
  have hu:1≤β+α:=by linarith
  let F:=baurLiteralModes n (show (n:ℝ)≤β+α by linarith)
  let A:=baurLiteralFamily n B hB F hα hsmall.le hu
  have hN(i:Fin n):0<actualGeneralTrialN i α (β+α) (F.value i) (F.mode i).toActualRegularRadialEigen:=by
    have hb := baur_literal_middle_bound i.val (show 3≤β+α by linarith) (F.mode i) (F.upper i) (F.literal i)
    have H:=actual_general_trial_mass_bound i α (β+α) (F.value i) 1 (3/2) (1/2) (Real.exp (-(3/2)))
      (F.mode i).toActualRegularRadialEigen hα hsmall.le le_rfl (by norm_num) (by linarith)
      (by norm_num) (Real.exp_pos _) hb.1
      (fun x hx=>actual_general_weight_lower_on_middle i.val 1 (3/2) le_rfl x hx)
    exact H.1.trans_le H.2
  have hK(i:Fin n):0<2*Real.pi*((2/B)^(i:ℕ)/B):=by positivity
  refine ⟨A,hα,?_,?_⟩
  · intro i
    rw [(baur_literal_family_mass_energy n B hB F hα hsmall.le hu i).1]
    exact mul_pos (hK i) (hN i)
  · intro i
    have q:=hTrial hα F i
    unfold actualGeneralTrialRayleigh at q
    have q':= (div_lt_iff₀ (hN i)).mp q
    rw [(baur_literal_family_mass_energy n B hB F hα hsmall.le hu i).1,
      (baur_literal_family_mass_energy n B hB F hα hsmall.le hu i).2]
    have q'' :=mul_lt_mul_of_pos_left q' (show 0<2*B by positivity)
    have q''' :=mul_lt_mul_of_pos_left q'' (hK i)
    linarith

theorem baur_actual_annular_physical_strict_trial (n:ℕ) (hn:3≤n) (B:ℝ) (hB:0<B) {β:ℝ}
    (hβ:(n:ℝ)≤β) (E:BaurLiteralModes n β) (t:Fin n) (ht:t.val=n-1):
    ∀ᶠ α in 𝓝[>] (0:ℝ),ActualGenericStrictTrialUpper B n (actualRadius B α) (actualRadius B (β+α))
      (B+2*B*E.value t) := by
  filter_upwards [baur_actual_annular_physical_family n hn B hB hβ E t ht] with α h
  obtain ⟨A,hα,hM,hE⟩:=h
  have hβ3 : (3:ℝ)≤n := by exact_mod_cast hn
  have hβ0:0<β:=by linarith
  exact actual_generic_family_strict_trial B A (actual_radius_positive B α hB hα)
    (actual_radius_monotone B hB (by linarith)) _ hM hE

#print axioms baurLiteralFamily
#print axioms baur_literal_family_mass_energy
#print axioms baur_actual_annular_physical_family
#print axioms baur_actual_annular_physical_strict_trial
end BaurAnnulus
