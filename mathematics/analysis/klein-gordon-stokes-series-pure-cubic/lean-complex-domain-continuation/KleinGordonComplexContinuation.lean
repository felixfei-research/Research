import KleinGordonRayScaling

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- Canonical complex Borel field on the nonreal domain, with the original
germ retained on the real axis for the purpose of its initial overlap. -/
noncomputable def complexBorelContinuation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (z : ℂ) : Wiener :=
  if z.im≠0 then z⁻¹ • canonicalGermRay c C q hc3 hC hq hc z 1
  else (actualWienerSeries c).sum z

theorem complexBorelContinuation_analyticAt (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p0 : ℂ) (hp0 : p0.im≠0) :
    AnalyticAt ℂ (complexBorelContinuation c C q hc3 hC hq hc) p0 := by
  have hp : p0≠0 := by intro h;apply hp0;simp [h]
  have hI : AnalyticAt ℂ (fun z:ℂ=>z⁻¹) p0 := analyticAt_inv hp
  have hA : AnalyticAt ℂ (fun z=>z⁻¹ • canonicalGermRay c C q hc3 hC hq hc z 1) p0 :=
    hI.smul (canonicalGermRay_analyticAt c C q hc3 hC hq hc p0 hp0 1 zero_le_one)
  apply hA.congr
  have hnr : ∀ᶠ p in nhds p0,p.im≠0 := Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp0)
  filter_upwards [hnr] with p hp
  simp [complexBorelContinuation,hp]

/-- Positive real rescaling of the direction does not change the underlying
complex Borel field. This is compatibility of the separately proved real-ray
solutions by their actual uniqueness theorem. -/
theorem complexBorelContinuation_matches_ray (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : p.im≠0) (t : ℝ) (ht : 0≤t) :
    canonicalGermRay c C q hc3 hC hq hc p t =
      p • complexBorelContinuation c C q hc3 hC hq hc ((t:ℂ)*p) := by
  let f := canonicalGermRay c C q hc3 hC hq hc p
  have hf := canonicalGermRay_spec c C q hc3 hC hq hc p hp
  by_cases ht0 : t=0
  · subst t
    obtain ⟨a,ha,he⟩ := hf.2.2.2.1
    change f 0=p • complexBorelContinuation c C q hc3 hC hq hc (((0:ℝ):ℂ)*p)
    have hh : f 0=p • (actualWienerSeries c).sum (((0:ℝ):ℂ)*p) := he 0 ⟨le_rfl,ha.le⟩
    rw [hh]
    simp [complexBorelContinuation]
  · have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hz : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero ht0 hp
    have hScaled := actualGermRay_scale c p f hf t ht'
    have he : (t:ℂ)*p=p*(t:ℂ) := mul_comm _ _
    rw [←he] at hScaled
    have hF := actual_germ_ray_unique c C q hq hc ((t:ℂ)*p) hz (canonicalGermRay c C q hc3 hC hq hc ((t:ℂ)*p)) (scaleRay f t)
      (canonicalGermRay_spec c C q hc3 hC hq hc _ hz) hScaled
    rw [complexBorelContinuation,if_pos hz,hF]
    change f t=p • (((t:ℂ)*p)⁻¹ • ((t:ℂ) • f (t*1)))
    rw [mul_one,smul_smul,smul_smul]
    have hp0 : p≠0 := by intro h;apply hp;simp [h]
    have ht0' : (t:ℂ)≠0 := by exact_mod_cast ht0
    rw [show p*((t:ℂ)*p)⁻¹*(t:ℂ)=1 by field_simp,one_smul]

end KGActual
#print axioms KGActual.complexBorelContinuation_analyticAt
#print axioms KGActual.complexBorelContinuation_matches_ray
