import ChasmanActualExtendedProfile

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

/- Exact already-existing public provider derivative proofs replayed locally under
fresh private names solely to expose the required physical profile facts;
new audits below count only the new endpoint uses, not these prior results. -/
private theorem replay_hasDerivAt_posFactor {c r : ℝ} (hr : 0 < r) :
    HasDerivAt (positiveFactor c) ((-c-1)*positiveFactor c r/r) r := by
  unfold positiveFactor
  convert (((Real.hasDerivAt_log hr.ne').const_mul (-c-1)).exp) using 1 <;> ring

private theorem replay_pos_derivatives {B1 q1 c r : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    HasDerivAt (posB B1 q1 c) (-posQ q1 c r) r ∧
    HasDerivAt (posQ q1 c) ((-c-2)*posQ q1 c r/r) r ∧
    HasDerivAt (posA B1 q1 c) (c*posQ q1 c r) r ∧
    HasDerivAt (posRho B1 q1 c) (posA B1 q1 c r) r := by
  have hc' : 1+c ≠ 0 := (by linarith : 0 < 1+c).ne'
  have hL := replay_hasDerivAt_posFactor (c := c) hr
  have hB : HasDerivAt (posB B1 q1 c) (-posQ q1 c r) r := by
    unfold posB posQ
    convert (hasDerivAt_const r B1).sub
      (((hasDerivAt_const r (1:ℝ)).sub hL).const_mul (q1/(1+c))) using 1 <;>
      field_simp [hr.ne',hc'] <;> ring
  have hQ : HasDerivAt (posQ q1 c) ((-c-2)*posQ q1 c r/r) r := by
    unfold posQ
    convert (hL.const_mul q1).div (hasDerivAt_id r) hr.ne' using 1 <;> simp [id] <;>
      field_simp [hr.ne'] <;> ring
  have hA : HasDerivAt (posA B1 q1 c) (c*posQ q1 c r) r := by
    unfold posA
    convert hB.sub ((hasDerivAt_id r).mul hQ) using 1 <;> simp [id] <;>
      field_simp [hr.ne'] <;> ring
  have hρ : HasDerivAt (posRho B1 q1 c) (posA B1 q1 c r) r := by
    unfold posRho posA
    convert ((hasDerivAt_id r).mul hB) using 1 <;> simp [id] <;> ring
  exact ⟨hB,hQ,hA,hρ⟩

private theorem replay_pos_state {B1 q1 c r : ℝ}
    (hr : 1 ≤ r) (hc : 0 ≤ c) (hq1 : 0 < q1) (hA1 : q1 < B1) :
    0 < posQ q1 c r ∧ 0 < posA B1 q1 c r ∧ posA B1 q1 c r < posB B1 q1 c r := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 1+c := by linarith
  have hQ : 0 < posQ q1 c r := by unfold posQ positiveFactor; positivity
  have hL : positiveFactor c r ≤ 1 := by
    unfold positiveFactor
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hr))
  have he : posA B1 q1 c r = B1-q1 + (c*q1/(1+c))*(1-positiveFactor c r) := by
    unfold posA posB posQ
    field_simp [hr0.ne',hden.ne'] <;> ring
  have hA : 0 < posA B1 q1 c r := by
    rw [he]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr hA1)
      (mul_nonneg (div_nonneg (mul_nonneg hc hq1.le) hden.le) (sub_nonneg.mpr hL))
  have hAB : posA B1 q1 c r < posB B1 q1 c r := by
    unfold posA; exact sub_lt_self _ (mul_pos hr0 hQ)
  exact ⟨hQ,hA,hAB⟩

private theorem replay_posPow_shift {k r : ℝ} (hr : 0 < r) :
    posPow (1-k) r = r*posPow (-k) r := by
  unfold posPow
  rw [show (1-k)*Real.log r = Real.log r + (-k)*Real.log r by ring,
    Real.exp_add, Real.exp_log hr]

private theorem replay_auxIntegral_identity (k r : ℝ) :
    posPow (1-k) r = 1+(1-k)*auxIntegral k r := by
  by_cases hk : k=1
  · subst k; simp [posPow]
  · have h : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    simp only [auxIntegral, if_neg hk]
    field_simp [h] <;> ring

private theorem replay_auxIntegral_nonneg {k r : ℝ} (hr : 1 ≤ r) :
    0 ≤ auxIntegral k r := by
  have hl := Real.log_nonneg hr
  by_cases hk : k=1
  · simp [auxIntegral,hk,hl]
  · simp only [auxIntegral, if_neg hk]
    by_cases hk' : k ≤ 1
    · apply div_nonneg _ (sub_nonneg.mpr hk')
      unfold posPow
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hk') hl))
    · exact div_nonneg_iff.mpr (Or.inr ⟨by
        unfold posPow
        exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_ge hk')) hl)),
        sub_nonpos.mpr (le_of_not_ge hk')⟩)

private theorem replay_posPow_deriv {a r : ℝ} (hr : 0 < r) :
    HasDerivAt (posPow a) (a*posPow a r/r) r := by
  unfold posPow
  convert (((Real.hasDerivAt_log hr.ne').const_mul a).exp) using 1 <;> ring

private theorem replay_auxIntegral_deriv {k r : ℝ} (hr : 0 < r) :
    HasDerivAt (auxIntegral k) (posPow (-k) r) r := by
  by_cases hk : k=1
  · subst k
    have hh : posPow (-1) r = r⁻¹ := by
      unfold posPow
      rw [neg_one_mul, Real.exp_neg, Real.exp_log hr]
    rw [hh]
    rw [show auxIntegral 1 = Real.log by funext x; simp [auxIntegral]]
    exact Real.hasDerivAt_log hr.ne'
  · have h : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    rw [show auxIntegral k = (fun x => (posPow (1-k) x-1)/(1-k)) by
      funext x; simp [auxIntegral,hk]]
    have D := ((replay_posPow_deriv (a := 1-k) hr).sub (hasDerivAt_const r (1:ℝ))).div_const (1-k)
    convert D using 1
    simp only [sub_zero]
    rw [replay_posPow_shift hr]
    field_simp [hr.ne',h]

private theorem replay_neg_derivatives {A1 q1 k r : ℝ} (hr : 0 < r) :
    HasDerivAt (negRho A1 q1 k) (negAr A1 k r) r ∧
    HasDerivAt (negAr A1 k) (negPr A1 k r) r ∧
    HasDerivAt (negBr A1 q1 k) (-negQr A1 q1 k r) r ∧
    HasDerivAt (negQr A1 q1 k)
      ((k*negAr A1 k r/r-2*negQr A1 q1 k r)/r) r ∧
    HasDerivAt (negPr A1 k) ((k+1)*(k*negAr A1 k r/r)/r) r := by
  have hρ : HasDerivAt (negRho A1 q1 k) (negAr A1 k r) r := by
    unfold negRho negAr
    convert (hasDerivAt_const r (A1+q1)).add ((replay_auxIntegral_deriv (k:=k) hr).const_mul A1) using 1 <;> ring
  have hA : HasDerivAt (negAr A1 k) (negPr A1 k r) r := by
    unfold negAr negPr
    convert (replay_posPow_deriv (a := -k) hr).const_mul A1 using 1 <;> simp [negAr] <;> ring
  have hB : HasDerivAt (negBr A1 q1 k) (-negQr A1 q1 k r) r := by
    have hD := hρ.div (hasDerivAt_id r) hr.ne'
    unfold negBr negQr
    convert hD using 1 <;> simp [id] <;> ring
  have hQ : HasDerivAt (negQr A1 q1 k)
      ((k*negAr A1 k r/r-2*negQr A1 q1 k r)/r) r := by
    have hD := (hρ.sub ((hasDerivAt_id r).mul hA)).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero _ hr.ne')
    unfold negQr
    convert hD using 1 <;> simp [id,negPr] <;> field_simp [hr.ne'] <;> ring
  have hp : HasDerivAt (negPr A1 k) ((k+1)*(k*negAr A1 k r/r)/r) r := by
    have hD := (hA.const_mul (-k)).div (hasDerivAt_id r) hr.ne'
    unfold negPr
    convert hD using 1 <;> simp [id, negPr] <;> field_simp [hr.ne'] <;> ring
  exact ⟨hρ,hA,hB,hQ,hp⟩

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

def outsideρ(r:ℝ):ℝ:=if 0≤c then posRho (M.B 1) (M.q 1) c r
  else negRho (M.A 1) (M.q 1) M.negK r
def outsideA(r:ℝ):ℝ:=if 0≤c then posA (M.B 1) (M.q 1) c r
  else negAr (M.A 1) M.negK r
def outsideP(r:ℝ):ℝ:=if 0≤c then c*posQ (M.q 1) c r
  else negPr (M.A 1) M.negK r

lemma actual_outside_derivatives {r:ℝ} (hr:0<r):
    HasDerivAt M.outsideρ (M.outsideA r) r ∧ HasDerivAt M.outsideA (M.outsideP r) r := by
  unfold outsideρ outsideA outsideP
  by_cases hc:0≤c
  · simp only [if_pos hc]
    have H:=replay_pos_derivatives (B1:=M.B 1) (q1:=M.q 1) hr hc
    exact ⟨H.2.2.2,H.2.2.1⟩
  · simp only [if_neg hc]
    have H:=replay_neg_derivatives (A1:=M.A 1) (q1:=M.q 1) (k:=M.negK) hr
    exact ⟨H.1,H.2.1⟩

/-- Exact value, first and second derivative matching at r=1
of both actual exterior branches. -/
theorem actual_outside_matches (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI):
    M.outsideρ 1=M.ρ 1 ∧ M.outsideA 1=M.A 1 ∧ M.outsideP 1=M.P 1 := by
  have ⟨hA,hq,hB,hρ,hP⟩:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  by_cases hcn:0≤c
  · simp [outsideρ,outsideA,outsideP,hcn,posRho,posA,posB,posQ,positiveFactor,hρ,hP,hB]
  · have hK:M.negK*M.A 1=(-c)*M.q 1:=by unfold negK;field_simp [hA.ne']
    have haux:auxIntegral M.negK 1=0:=by
      by_cases H:M.negK=1<;>simp [auxIntegral,H,posPow]
    simp [outsideρ,outsideA,outsideP,hcn,negRho,negAr,negPr,posPow,haux,hρ,hP,hB]
    linarith

/-- Exterior radial profile is positive and increasing; in particular
bounded below by its positive matched boundary value. -/
theorem actual_outside_lower (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {r:ℝ} (hr:1≤r):
    0<M.ρ 1 ∧ M.ρ 1≤M.outsideρ r := by
  have ⟨hA,hq,hB,hρ,_⟩:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  have hρpos:0<M.ρ 1:=by rw [hρ,hB];positivity
  have hApos(t:ℝ)(ht:1≤t):0<M.outsideA t:=by
    by_cases hcn:0≤c
    · rw [outsideA,if_pos hcn]
      exact (replay_pos_state ht hcn hq (by linarith)).2.1
    · rw [outsideA,if_neg hcn]
      unfold negAr posPow
      positivity
  have hMono:MonotoneOn M.outsideρ (Ici (1:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro t ht
      exact (M.actual_outside_derivatives (show 0<t by linarith only [mem_Ici.mp ht])).1.continuousAt.continuousWithinAt
    · intro t ht
      exact (M.actual_outside_derivatives (show 0<t by linarith only [mem_Ici.mp (interior_subset ht)])).1.differentiableAt.differentiableWithinAt
    · intro t ht
      have H:1≤t:=interior_subset ht
      rw [(M.actual_outside_derivatives (show 0<t by linarith)).1.deriv]
      exact (hApos t H).le
  have hM:=M.actual_outside_matches hd hs hτ hsD hc hc' hCJ hCI
  refine ⟨hρpos,?_⟩
  rw [←hM.1]
  exact hMono (show (1:ℝ)∈Ici (1:ℝ) from mem_Ici.mpr le_rfl) hr hr

/-- A continuous radial extension on the whole real axis for centering:
the values at nonnegative radii are the actual paper extension. -/
def centerρ(r:ℝ):ℝ:=M.extρ |r|

lemma actual_centerρ_agrees {r:ℝ} (hr:0≤r):M.centerρ r=M.extρ r:=by simp [centerρ,abs_of_nonneg hr]

theorem actual_centerρ_continuous (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI):
    Continuous M.centerρ:=by
  unfold centerρ extρ
  have E:(fun r=>if |r|≤1 then M.ρ |r| else if 0≤c then
      posRho (M.B 1) (M.q 1) c |r| else negRho (M.A 1) (M.q 1) M.negK |r|)=
      (fun r=>if |r|≤1 then M.ρ |r| else M.outsideρ |r|):=rfl
  rw [E]
  apply continuous_if_le continuous_abs continuous_const
  · intro x hx
    exact (M.actual_profile_derivatives ⟨abs_nonneg _,hx⟩).1.continuousAt.comp continuous_abs.continuousAt |>.continuousWithinAt
  · intro x hx
    have H : 0 < |x| := by linarith only [(show 1≤|x| from hx)]
    exact ((M.actual_outside_derivatives H).1.continuousAt.comp continuous_abs.continuousAt).continuousWithinAt
  · intro x hx
    rw [hx]
    exact (M.actual_outside_matches hd hs hτ hsD hc hc' hCJ hCI).1.symm

theorem actual_centerρ_nonnegative (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI) (horig:M.ρ 0=0) :
    ∀ r,0≤r→0≤M.centerρ r := by
  have ⟨_,_,hγ⟩:=M.actual_moment_signs hs hτ hsD hc hCJ hCI
  intro r hr
  rw [M.actual_centerρ_agrees hr]
  by_cases h:r≤1
  · rw [(M.actual_extended_inside h).1]
    by_cases H:r=0
    · rw [H,horig]
    · have hrp:0<r:=lt_of_le_of_ne hr (Ne.symm H)
      have Hs:=M.actual_JI_signs hd hs hτ hsD hCJ hCI ⟨hrp,h⟩
      unfold ρ
      exact (add_pos Hs.1 (mul_pos hγ Hs.2.2.1)).le
  · have H:=M.actual_outside_lower hd hs hτ hsD hc hc' hCJ hCI (le_of_not_ge h)
    unfold extρ
    rw [if_neg h]
    change 0≤M.outsideρ r
    exact (H.1.trans_le H.2).le

theorem actual_centerρ_uniform_tail (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI):
    0<M.ρ 1 ∧ ∀ r,1≤r→M.ρ 1≤M.centerρ r:=by
  refine ⟨(M.actual_outside_lower hd hs hτ hsD hc hc' hCJ hCI (r:=1) le_rfl).1,?_⟩
  intro r hr
  rw [M.actual_centerρ_agrees (by linarith)]
  by_cases H:r≤1
  · have E:r=1:=le_antisymm H hr
    subst r
    rw [(M.actual_extended_inside le_rfl).1]
  · unfold extρ;rw [if_neg H]
    exact (M.actual_outside_lower hd hs hτ hsD hc hc' hCJ hCI hr).2

end ActualRegularBesselMode

#print axioms ActualRegularBesselMode.actual_outside_matches
#print axioms ActualRegularBesselMode.actual_outside_lower
#print axioms ActualRegularBesselMode.actual_centerρ_continuous
#print axioms ActualRegularBesselMode.actual_centerρ_nonnegative
#print axioms ActualRegularBesselMode.actual_centerρ_uniform_tail
end
end ChasmanFreePlate
