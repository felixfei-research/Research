import ChasmanActualProfileOrder
import ChasmanActualTrialDensities

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

def negK:ℝ:=(-c)*M.q 1/M.A 1
def extρ(r:ℝ):ℝ:=
  if r≤1 then M.ρ r else if 0≤c then posRho (M.B 1) (M.q 1) c r
  else negRho (M.A 1) (M.q 1) M.negK r
def extA(r:ℝ):ℝ:=
  if r≤1 then M.A r else if 0≤c then posA (M.B 1) (M.q 1) c r
  else negAr (M.A 1) M.negK r
def extP(r:ℝ):ℝ:=
  if r≤1 then M.P r else if 0≤c then c*posQ (M.q 1) c r
  else negPr (M.A 1) M.negK r
def extB:ℝ→ℝ:=radialB M.extρ
def extQ:ℝ→ℝ:=radialQ M.extρ M.extA

/-- Boundary positivity and compatibility from the actual normalized
degree-one moment and Bessel recurrence, not a sign hypothesis. -/
theorem actual_boundary_data (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI):
    0<M.A 1 ∧ 0<M.q 1 ∧ M.B 1=M.A 1+M.q 1 ∧ M.ρ 1=M.B 1 ∧
      M.P 1=c*M.q 1 := by
  have ⟨_,hMI,hγ⟩:=M.actual_moment_signs hs hτ hsD hc hCJ hCI
  have hbd:=M.actual_profile_boundary_moment hMI
  have H:=M.actual_JI_signs hd hs hτ hsD hCJ hCI (r:=1) (by norm_num)
  have hA:0<M.A 1:=by unfold A;exact add_pos H.2.1 (mul_pos hγ H.2.2.2.1)
  have h1:0<M.h 1:=by
    unfold h
    apply actual_boundary_h_positive (D:=(d:ℝ)+2) (qJ:=radialQ M.J M.Jd 1)
      (qI:=radialQ M.I M.Id 1) (C:=(d:ℝ)-1-c) (MI:=M.MI) (MJ:=M.MJ) (J3:=M.J3) (I3:=M.I3)
      (by positivity) hs (add_pos hs hτ) H.1 H.2.2.1 (by linarith) hMI M.J3pos M.I3pos M.Jrec M.Irec
    · unfold MJ;rw [M.JODE 1 (by norm_num)];ring
    · unfold MI;rw [M.IODE 1 (by norm_num)];ring
    · rfl
  have hODE:=M.actual_profile_ODE (r:=1) (by norm_num)
  have he:M.h 1=(((d:ℝ)-1)-c)*M.q 1:=by linarith only [hODE,hbd]
  have hq:0<M.q 1:=by
    rw [he] at h1
    exact (mul_pos_iff_of_pos_left (sub_pos.mpr hc')).mp h1
  refine ⟨hA,hq,?_,?_,hbd⟩
  · unfold q radialQ B; simp
  · unfold B radialB;simp

/-- The actual shear boundary identity yields the quantitative auxetic
continuation exponent cap k≤(tau+s)/d. -/
theorem actual_negative_k_cap (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hcNeg:c<0) (hCJ:0<CJ) (hCI:0<CI)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1):
    0<M.negK ∧ M.negK*M.A 1=(-c)*M.q 1 ∧ M.negK≤(τ+s)/(d:ℝ) := by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hc':c<(d:ℝ)-1:=by linarith
  have ⟨hA,hq,_,_,_⟩:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  have ⟨_,_,hγ⟩:=M.actual_moment_signs hs hτ hsD hc hCJ hCI
  have hId:0<M.Id 1:=(M.actual_JI_signs hd hs hτ hsD hCJ hCI (r:=1) (by norm_num)).2.2.2.1
  have hIdMul:0≤(2*s+τ)*M.γ*M.Id 1:=by positivity
  have hdH:s*M.Jd 1-(s+τ)*M.γ*M.Id 1≤s*M.A 1:=by
    unfold A
    linarith only [hIdMul]
  have hShear':(((d:ℝ)-1)-c)*M.q 1≤(τ+s)*M.A 1:=by nlinarith only [hShear,hdH]
  have hKrel:M.negK*M.A 1=(-c)*M.q 1:=by
    unfold negK;field_simp [hA.ne']
  have hKpos:0<M.negK:=div_pos (mul_pos (neg_pos.mpr hcNeg) hq) hA
  have hn:0 < -c:=neg_pos.mpr hcNeg
  have hn1:-c<1:=by linarith
  have hD:0<(d:ℝ):=by linarith
  have hDen:0<((d:ℝ)-1)-c:=by linarith
  have hRatio:(-c)/(((d:ℝ)-1)-c)≤1/(d:ℝ):=by
    apply (div_le_div_iff₀ hDen hD).2
    nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (show 0≤1+c by linarith)]
  have hStage:M.negK≤(-c)/(((d:ℝ)-1)-c)*(τ+s):=by
    unfold negK
    apply (div_le_iff₀ hA).2
    have H:=mul_le_mul_of_nonneg_left hShear' (div_nonneg hn.le hDen.le)
    have E:(-c)/(((d:ℝ)-1)-c)*((((d:ℝ)-1)-c)*M.q 1)=(-c)*M.q 1:=by field_simp
    rw [E] at H
    nlinarith only [H]
  exact ⟨hKpos,hKrel,hStage.trans (by
    have H:=mul_le_mul_of_nonneg_right hRatio (add_nonneg hτ.le hs.le)
    convert H using 1 <;> ring)⟩

lemma actual_extended_inside {r:ℝ} (hr:r≤1):
    M.extρ r=M.ρ r ∧ M.extA r=M.A r ∧ M.extP r=M.P r ∧
    M.extB r=M.B r ∧ M.extQ r=M.q r := by
  simp [extρ,extA,extP,extB,extQ,B,q,radialB,radialQ,hr]

lemma actual_extended_positive {r:ℝ} (hr:1<r) (hc:0≤c):
    M.extρ r=posRho (M.B 1) (M.q 1) c r ∧
    M.extA r=posA (M.B 1) (M.q 1) c r ∧
    M.extP r=c*posQ (M.q 1) c r ∧
    M.extB r=posB (M.B 1) (M.q 1) c r ∧
    M.extQ r=posQ (M.q 1) c r := by
  have hn:¬(r≤1):=not_le.mpr hr
  have hrp:0<r:=by linarith
  simp only [extρ,extA,extP,extB,extQ,radialB,radialQ,if_neg hn,if_pos hc]
  refine ⟨trivial,trivial,trivial,?_,?_⟩
  · unfold posRho
    field_simp [hrp.ne']
  · unfold posRho posA
    field_simp [hrp.ne'] <;> ring

lemma actual_extended_negative {r:ℝ} (hr:1<r) (hc:c<0):
    M.extρ r=negRho (M.A 1) (M.q 1) M.negK r ∧
    M.extA r=negAr (M.A 1) M.negK r ∧
    M.extP r=negPr (M.A 1) M.negK r ∧
    M.extB r=negBr (M.A 1) (M.q 1) M.negK r ∧
    M.extQ r=negQr (M.A 1) (M.q 1) M.negK r := by
  have hn:¬(r≤1):=not_le.mpr hr
  have hc':¬(0≤c):=not_le.mpr hc
  have hrp:0<r:=by linarith
  simp only [extρ,extA,extP,extB,extQ,radialB,radialQ,if_neg hn,if_neg hc',negBr]
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  unfold negQr
  field_simp [hrp.ne'] <;> ring

def extDensity (ω r:ℝ):ℝ :=
  density ((d:ℝ)-1) c τ ω (M.extρ r) (M.extA r) (M.extB r) (M.extQ r) (M.extP r)

/-- Both physical matched exterior continuations and actual interior
comparison assembled, with the actual auxetic cap derived from shear. -/
theorem actual_full_radial_density_order (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {ω:ℝ} (hω:ω=s*(s+τ)) (haff:ω≤τ*((d:ℝ)+2))
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1):
    (∀ r:ℝ, 0 < r → r < 1 → M.extDensity ω 1 < M.extDensity ω r) ∧
      (∀ r:ℝ, 1 < r → M.extDensity ω r < M.extDensity ω 1) := by
  have H1:=M.actual_extended_inside (r:=1) le_rfl
  have ⟨hA,hq,hB,hρ,hP⟩:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  have hωp:0<ω:=by rw [hω];positivity
  constructor
  · intro r hr hr1
    have H:=M.actual_extended_inside hr1.le
    unfold extDensity
    rw [H1.1,H1.2.1,H1.2.2.1,H1.2.2.2.1,H1.2.2.2.2,
      H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]
    exact M.actual_profile_interior_density_order hd hs hτ hsD hc hc' hCJ hCI hω haff hr hr1
  · intro r hr
    have hBoundary:M.extDensity ω 1=
      reduced ((d:ℝ)-1) ((((d:ℝ)-1)-c)*(3+c)) τ ω (M.ρ 1) (M.A 1) (M.B 1) (M.q 1):=by
      unfold extDensity
      rw [H1.1,H1.2.1,H1.2.2.1,H1.2.2.2.1,H1.2.2.2.2,hP,density]
      simp
    rw [hBoundary]
    unfold extDensity
    by_cases hcn:0≤c
    · have H:=M.actual_extended_positive hr hcn
      rw [H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]
      have hAeq:M.A 1=M.B 1-M.q 1:=by linarith
      rw [hρ,hAeq]
      exact positive_exterior_density_lt hr hcn hc' hτ hωp hq (by linarith)
    · have hcneg:c<0:=lt_of_not_ge hcn
      have H:=M.actual_extended_negative hr hcneg
      rw [H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]
      have ⟨hk,hkrel,hkcap⟩:=M.actual_negative_k_cap hd hs hτ hsD hc hcneg hCJ hCI hShear
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have H':=negative_exterior_density_lt (m:=(d:ℝ)-1) (ν:=-c) (s:=s) (A1:=M.A 1) (q1:=M.q 1)
        (k:=M.negK) (ω:=ω) (τ:=τ) hr (by linarith) (neg_pos.mpr hcneg) (by linarith)
        hτ hωp (by linarith) hA hq hk hkrel (by convert hkcap using 1 <;> ring)
      rw [hρ,hB]
      convert H' using 1 <;> ring

end ActualRegularBesselMode

/-- Exact combined physical density from the verified coordinate jets
and all matrix contractions for arbitrary nonzero radial coordinate. -/
def trialCombinedPhysicalDensity {d:ℕ} (σ τ ω:ℝ) (ρ A P:ℝ→ℝ) (x:Fin d→ℝ):ℝ :=
  (1-σ)*(∑ i,∑ j,∑ k,(actualTrialHessian ρ A P x i j k)^2)+
  σ*(∑ i,(∑ j,actualTrialHessian ρ A P x i j j)^2)+
  τ*(∑ i,∑ j,(actualTrialGradient ρ A x i j)^2)-ω*(∑ i,(actualRadialTrial ρ x i)^2)

theorem actual_trial_combined_density_eq {d:ℕ} (σ τ ω:ℝ) (ρ A P:ℝ→ℝ)
    (x:Fin d→ℝ) (hr:0<actualRadius x):
    trialCombinedPhysicalDensity σ τ ω ρ A P x =
      density ((d:ℝ)-1) (((d:ℝ)-1)*σ) τ ω
        (ρ (actualRadius x)) (A (actualRadius x)) (ρ (actualRadius x)/actualRadius x)
        (actualTrialQ ρ A x) (P (actualRadius x)) := by
  unfold trialCombinedPhysicalDensity
  rw [actual_trial_hessian_sq_sum ρ A P x hr,actual_trial_gradient_sq_sum ρ A x hr,
    actual_trial_mass_sq_sum ρ x hr]
  simp_rw [actual_trial_laplacian ρ A P x hr,mul_pow,←Finset.mul_sum,actual_unit_radius_norm x hr,mul_one]
  unfold density reduced
  ring

#print axioms ActualRegularBesselMode.actual_boundary_data
#print axioms ActualRegularBesselMode.actual_negative_k_cap
#print axioms ActualRegularBesselMode.actual_full_radial_density_order
#print axioms actual_trial_combined_density_eq
end
end ChasmanFreePlate
