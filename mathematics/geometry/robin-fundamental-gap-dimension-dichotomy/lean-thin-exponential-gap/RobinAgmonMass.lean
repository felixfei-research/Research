import RobinWeakWeighted

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

theorem actual_agmon_barrier_mass {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {D κ ε c B : ℝ} (hD : 0<D) (hκ : 0<κ) (hε : 0<ε) (hc : 0<c) (hB : 0≤B)
    (hκc : κ^2≤c/2)
    {x ψ V : P→ℝ} (hm : Measurable x)
    (hmass : Integrable (fun z => (ψ z)^2) μ) (hnorm : (∫ z,(ψ z)^2 ∂μ)=1)
    (hW : Integrable (fun z => (wall D κ ε (x z)*ψ z)^2) μ)
    (hD' : Integrable (fun z => (wallSlope D κ ε (x z)*ψ z)^2) μ)
    (hV' : Integrable (fun z => V z*(wall D κ ε (x z)*ψ z)^2) μ)
    (hbarr : ∀ᵐ z ∂μ, |x z|<D/4 → c/ε≤V z)
    (hfloor : ∀ᵐ z ∂μ, -B/ε≤V z)
    (hEnergy : (∫ z,V z*(wall D κ ε (x z)*ψ z)^2 ∂μ)≤
      ∫ z,(wallSlope D κ ε (x z)*ψ z)^2 ∂μ) :
    (∫ z in {z | |x z|≤D/8},(ψ z)^2 ∂μ) ≤ (2*B/c)*Real.exp (-κ*D/(4*Real.sqrt ε)) := by
  let S : Set P := {z | |x z|<D/4}
  let I : Set P := {z | |x z|≤D/8}
  let W z := (wall D κ ε (x z)*ψ z)^2
  let M z := (ψ z)^2
  have hm' : Measurable (fun z => |x z|) := by fun_prop
  have hs : MeasurableSet S := measurableSet_lt hm' measurable_const
  have hi : MeasurableSet I := measurableSet_le hm' measurable_const
  have hSub : I⊆S := fun v hv => lt_of_le_of_lt (show |x v|≤D/8 from hv) (show D/8<D/4 by linarith)
  have hc' : 0<c/(2*ε) := by positivity
  have hSlope : (κ/(Real.sqrt ε))^2≤ c/(2*ε) := by
    rw [div_pow,Real.sq_sqrt hε.le,show c/(2*ε)= (c/2)/ε by ring]
    exact div_le_div_of_nonneg_right hκc hε.le
  have hpt : ∀ᵐ z ∂μ, (c/(2*ε))*S.indicator W z-(B/ε)*M z ≤
      V z*W z-(wallSlope D κ ε (x z)*ψ z)^2 := by
    filter_upwards [hbarr,hfloor] with z hVz hfz
    by_cases hz : z∈S
    · rw [indicator_of_mem hz]
      have hZ := hVz hz
      have hh := mul_le_mul_of_nonneg_right hZ (sq_nonneg (wall D κ ε (x z)*ψ z))
      have hd := mul_le_mul_of_nonneg_right hSlope (sq_nonneg (wall D κ ε (x z)*ψ z))
      have hb := mul_nonneg (div_nonneg hB hε.le) (sq_nonneg (ψ z))
      have he := wall_squared_slope (κ:=κ) (ε:=ε) (show |x z|<D/4 from hz)
      dsimp [W,M]
      simp only [mul_pow]
      rw [he]
      rw [show c/ε=2*(c/(2*ε)) by ring] at hh
      ring_nf at hh hd hb ⊢
      linarith only [hh,hd,hb]
    · rw [indicator_of_notMem hz]
      have hout := wall_outside (κ:=κ) (ε:=ε) (show D/4≤|x z| from le_of_not_gt hz)
      dsimp [W,M]
      simp only [hout.1,hout.2,one_mul,zero_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero,zero_sub]
      simpa only [mul_zero,zero_sub,neg_mul] using mul_le_mul_of_nonneg_right
        (show -(B/ε)≤V z by simpa only [neg_div] using hfz) (sq_nonneg (ψ z))
  have H := integral_mono_ae (((hW.indicator hs).const_mul (c/(2*ε))).sub (hmass.const_mul (B/ε)))
    (hV'.sub hD') hpt
  simp only [Pi.sub_apply] at H
  rw [integral_sub ((hW.indicator hs).const_mul _) (hmass.const_mul _),
    integral_sub hV' hD',integral_const_mul,integral_const_mul,integral_indicator hs,hnorm,mul_one] at H
  have hWall : (∫ z in S,W z ∂μ) ≤ 2*B/c := by
    have hh : c/(2*ε)*(∫ z in S,W z ∂μ)≤B/ε := by
      linarith only [H,hEnergy]
    apply (le_div_iff₀ hc).mpr
    have hh' := mul_le_mul_of_nonneg_right hh (show 0≤2*ε by positivity)
    have hcalc : c/(2*ε)*(∫ z in S,W z ∂μ)*(2*ε)= (∫ z in S,W z ∂μ)*c := by field_simp <;> ring
    have hcalc' : B/ε*(2*ε)=2*B := by field_simp
    simpa only [hcalc,hcalc'] using hh'
  have hExp := integral_mono_ae (μ:=μ.restrict I)
    (hmass.integrableOn.const_mul (Real.exp (κ*D/(4*Real.sqrt ε))))
    hW.integrableOn (by
      filter_upwards [ae_restrict_mem hi] with z hz
      have hh := mul_le_mul_of_nonneg_right (wall_squared_lower (ε:=ε) hκ.le (show |x z|≤D/8 from hz)) (sq_nonneg (ψ z))
      change Real.exp (κ*D/(4*Real.sqrt ε))*(ψ z)^2≤W z
      simpa only [W,mul_pow] using hh)
  rw [integral_const_mul] at hExp
  have hmono : (∫ z in I,W z ∂μ)≤∫ z in S,W z ∂μ :=
    setIntegral_mono_set hW.integrableOn (Filter.Eventually.of_forall (fun z => sq_nonneg _))
      (Filter.Eventually.of_forall hSub)
  have hE := (hExp.trans hmono).trans hWall
  have hE' : (∫ z in I,M z ∂μ) ≤ (2*B/c)/Real.exp (κ*D/(4*Real.sqrt ε)) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa [mul_comm] using hE
  simpa [M,I,div_eq_mul_inv,←Real.exp_neg] using hE'

end RobinThin
