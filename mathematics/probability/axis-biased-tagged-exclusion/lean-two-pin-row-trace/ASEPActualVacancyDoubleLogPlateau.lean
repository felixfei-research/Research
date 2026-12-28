import ASEPActualVacancyHHCommutator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualCutoffPlateauDifference (χ1 χ2:ℝ→ℝ) (M1 M2 γ R:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0≤γ) (hγ1:γ≤1)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (n:ℕ):
    ‖(actualDoubleLogCutoff χ1 χ2 γ 0 R n:ℂ)-(actualDoubleLogCutoff χ1 χ2 γ 0 R (n+1):ℂ)‖≤
       (M1+M2)/(R*((n:ℝ)+1)):=by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  let a:=actualCutoffFirstArgument γ 0 (n+1)
  let a₀:=actualCutoffFirstArgument γ 0 n
  let b:=actualCutoffSecondArgument γ 0 (n+1)
  let b₀:=actualCutoffSecondArgument γ 0 n
  have hb:1≤actualCutoffDegreeScale γ 0 n:=by
    unfold actualCutoffDegreeScale
    exact (Real.one_le_rpow (by linarith [show 0≤(n:ℝ) by positivity]) hγ).trans (le_max_left _ _)
  have h1:|a-a₀|≤1/((n:ℝ)+1):=by
    have hh:=actualCutoffFirstFactorLogDifference γ 0 hγ hγ1 n
    have hd:0≤a-a₀ ∧ a-a₀≤1/((n:ℝ)+actualCutoffDegreeScale γ 0 n):=by
      simpa [a,a₀,actualCutoffFirstArgument] using hh
    rw [abs_of_nonneg hd.1]
    apply hd.2.trans
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2:|b-b₀|≤1/((n:ℝ)+1):=by
    have hh:=actualCutoffSecondFactorLogDifference γ 0 hγ hγ1 n
    change 0≤b-b₀ ∧ b-b₀≤1/((n:ℝ)+1) ∧ _ at hh
    rw [abs_of_nonneg hh.1]
    exact hh.2.1
  let X:=χ1 (a/R)
  let X₀:=χ1 (a₀/R)
  let Y:=χ2 (b/R)
  let Y₀:=χ2 (b₀/R)
  have hx:|X|≤1:=by unfold X;rw [abs_of_nonneg (hχ1 _).1];exact (hχ1 _).2
  have hy:|Y₀|≤1:=by unfold Y₀;rw [abs_of_nonneg (hχ2 _).1];exact (hχ2 _).2
  have hX:|X-X₀|≤M1/(R*((n:ℝ)+1)):=by
    have h:=hLip1 (a/R) (a₀/R)
    rw [←sub_div,abs_div,abs_of_pos hR] at h
    apply h.trans
    have hh:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hR.le) hM1
    apply hh.trans_eq
    rw [div_div,mul_comm ((n:ℝ)+1) R,mul_one_div]
  have hY:|Y-Y₀|≤M2/(R*((n:ℝ)+1)):=by
    have h:=hLip2 (b/R) (b₀/R)
    rw [←sub_div,abs_div,abs_of_pos hR] at h
    apply h.trans
    have hh:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hR.le) hM2
    apply hh.trans_eq
    rw [div_div,mul_comm ((n:ℝ)+1) R,mul_one_div]
  change |X*Y-X₀*Y₀|≤_
  rw [show X*Y-X₀*Y₀=(X-X₀)*Y₀+X*(Y-Y₀) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hX':|X-X₀| * |Y₀|≤|X-X₀|:=by simpa using mul_le_mul_of_nonneg_left hy (abs_nonneg (X-X₀))
  have hY':|X| * |Y-Y₀|≤|Y-Y₀|:=by simpa using mul_le_mul_of_nonneg_right hx (abs_nonneg (Y-Y₀))
  apply (add_le_add (hX'.trans hX) (hY'.trans hY)).trans
  rw [add_div]

theorem actualCutoffScalarOnHighRadius (χ1 χ2:ℝ→ℝ) (γ c C R s:ℝ) (hc:0<c) (hC:0<C) (hs:0<s)
    (n:ℕ) (hhigh:C*actualVacancyCutoffDelta γ c n≤s):
    actualDoubleLogCutoff χ1 χ2 γ (Real.log (C/s)/c) R n=actualDoubleLogCutoff χ1 χ2 γ 0 R n:=by
  have hd:0<actualVacancyCutoffDelta γ c n:=actualVacancyCutoffDelta_pos _ _ _
  have hlog:=Real.log_le_log (mul_pos hC hd) hhigh
  rw [Real.log_mul hC.ne' hd.ne',show Real.log (actualVacancyCutoffDelta γ c n)=-c*((n:ℝ)+1)^γ by simp [actualVacancyCutoffDelta]] at hlog
  have hh:Real.log (C/s)/c≤((n:ℝ)+1)^γ:=by
    rw [Real.log_div hC.ne' hs.ne']
    apply (div_le_iff₀ hc).2
    linarith
  have he:actualCutoffDegreeScale γ (Real.log (C/s)/c) n=actualCutoffDegreeScale γ 0 n:=by
    unfold actualCutoffDegreeScale
    rw [max_eq_left hh,max_eq_left (by positivity)]
  unfold actualDoubleLogCutoff actualCutoffFirstArgument actualCutoffSecondArgument
  rw [he]

theorem actualVacancyDoubleLogHighHighBound (χ1 χ2:ℝ→ℝ) (M1 M2 γ R ρ:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0≤γ) (hγ1:γ≤1) (hρ:0≤ρ) (hρ1:ρ≤1)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2):
    let c:=fun n=>(actualDoubleLogCutoff χ1 χ2 γ 0 R n:ℂ)
    (∑'n:ℕ,homogeneousSqMass n (actualHighDegreeOutput n (r n)
      (actualVacancyHighScalarCommutator ρ a c (actualHighTaggedOutput r j u hu) n)
      (actualVacancyHighScalarCommutator_l2 ρ a c _ (actualHighTaggedOutput_l2 r j u hu) n)))≤
      256*ENNReal.ofReal (((M1+M2)/R)^2)*(∑'n,complexExchangeEnergy n (u n)):=by
  intro c
  exact actualVacancyHighScalarCommutatorMass ρ (M1+M2) R hρ hρ1 (by positivity) hR c
    (fun n=>actualCutoffPlateauDifference χ1 χ2 M1 M2 γ R hR hM1 hM2 hγ hγ1 hχ1 hχ2 hLip1 hLip2 n) r j a u hu

#print axioms actualCutoffPlateauDifference
#print axioms actualCutoffScalarOnHighRadius
#print axioms actualVacancyDoubleLogHighHighBound
end
end ASEPTwoPin
