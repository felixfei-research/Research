import CaflischScalarInsertion
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace CaflischScalar
variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]

theorem scale_shell_error {d : ℕ} (hd : 2≤d) {R esc K p D₁ D₂ Jc : ℝ}
    (hR : 0<R) (hK : 0≤K) (hp : 0≤p) (hp1 : p<1)
    (h1 : 0≤D₁) (h2 : 0≤D₂) (hC : Jc≤esc*R^d) :
    Jc*(p/(1-p))*(K/R^(d-1)*D₁+K/R^(d-2)*D₂) ≤
      esc*(p/(1-p))*K*(D₁*R+D₂*R^2) := by
  have hdiv : 0≤p/(1-p) := div_nonneg hp (sub_nonneg.mpr hp1.le)
  have hr1 : 0≤K/R^(d-1) := div_nonneg hK (pow_nonneg hR.le _)
  have hr2 : 0≤K/R^(d-2) := div_nonneg hK (pow_nonneg hR.le _)
  have hk := mul_le_mul_of_nonneg_right hC (mul_nonneg hdiv (add_nonneg (mul_nonneg hr1 h1) (mul_nonneg hr2 h2)))
  rw [←mul_assoc] at hk
  refine hk.trans_eq ?_
  have hd₁ : d-1+1=d := by omega
  have hd₂ : d-2+2=d := by omega
  have hR₁ : R^d/R^(d-1)=R := (div_eq_iff (pow_ne_zero _ hR.ne')).mpr (by
    rw [mul_comm,←pow_succ,hd₁])
  have hR₂ : R^d/R^(d-2)=R^2 := (div_eq_iff (pow_ne_zero _ hR.ne')).mpr (by
    rw [mul_comm,←pow_add,hd₂])
  calc
    _ = esc*(p/(1-p))*K*(D₁*(R^d/R^(d-1))+D₂*(R^d/R^(d-2))) := by ring
    _ = _ := by rw [hR₁,hR₂]

theorem scalar_physical_shell_energy
    {μ : Measure Ω} {ν : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℕ} (hd : d=3 ∨ d=4) {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (E : ScalarMarkedRows μ ν d p) (J : Finset (Lattice d))
    (G : Ω×Ψ → Position d→ℝ) (ghost : Ω×Ψ → Lattice d→Position d)
    (Z₁ Z₂ : Ω×Ψ→Lattice d→ℝ)
    (hZ₁ : HasRemovalIntegrals E Z₁) (hZ₂ : HasRemovalIntegrals E Z₂)
    {R Ccard b Cgreen K D₁ D₂ : ℝ}
    (hR : 0<R) (hCard0 : 0<Ccard) (hCard : (J.card:ℝ)≤Ccard*R^d)
    (hb : 0<b) (hg : 0<Cgreen) (hK : 0≤K)
    (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hDecay₁ : Ccard*(p/(1-p))*K*D₁≤(b*Cgreen/4)*R)
    (hDecay₂ : Ccard*(p/(1-p))*K*D₂≤b*Cgreen/4)
    (hM₁ : ∀ j∈J, (∫ z,whenAbsent E Z₁ j z ∂μ.prod ν) ≤ D₁)
    (hM₂ : ∀ j∈J, (∫ z,whenAbsent E Z₂ j z ∂μ.prod ν) ≤ D₂)
    (hGreenInt : Integrable (E.greenCharge G ghost J) (μ.prod ν))
    (hGreen : Cgreen*R^2≤∫ z,E.greenCharge G ghost J z ∂μ.prod ν)
    (hInsert : ∀ z,∀ j∈J, z∈E.obs → E.accepted z j=true →
      b*G z (ghost z j) -
       (K/R^(d-1))*Z₁ (z.1,(E.L z.1).setBit j false z.2) j -
       (K/R^(d-2))*Z₂ (z.1,(E.L z.1).setBit j false z.2) j ≤
        E.Y z.1 ((E.L z.1).setBit j false z.2)-E.Y z.1 z.2) :
    ((b*Cgreen/(2*p))^2/Ccard)*R^(4-d) ≤
      ∑ j∈J,squareInfluence μ ν E.A₀ E.A E.L E.Y j := by
  have hd' : 2≤d := hd.elim (fun h=>by omega) (fun h=>by omega)
  have hE := scale_shell_error hd' hR hK hp.le hp1 hD₁ hD₂ hCard
  have h1 := mul_le_mul_of_nonneg_right hDecay₁ hR.le
  have h2 := mul_le_mul_of_nonneg_right hDecay₂ (sq_nonneg R)
  have he : (J.card:ℝ)*(p/(1-p))*(K/R^(d-1)*D₁+K/R^(d-2)*D₂) ≤
      (b*Cgreen/2)*R^2 := by
    exact hE.trans (by nlinarith only [h1,h2])
  have hi := actual_shell_insertion_sum E hp hp1 J G ghost Z₁ Z₂ hZ₁ hZ₂
    hb (by positivity : 0≤K/R^(d-1)) (by positivity : 0≤K/R^(d-2))
    hM₁ hM₂ hGreenInt hInsert
  have hg' := mul_le_mul_of_nonneg_left hGreen hb.le
  have hSig : (b*Cgreen/2)*R^2≤p*(∑ j∈J,meanInfluence μ ν E.A₀ E.A E.L E.Y j) := by
    nlinarith only [he,hi,hg']
  have hSig' : (b*Cgreen/(2*p))*R^2≤∑ j∈J,meanInfluence μ ν E.A₀ E.A E.L E.Y j := by
    have hh : ((b*Cgreen/2)*R^2)/p≤_ := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hSig)
    convert hh using 1
    ring
  have hsquare := pow_le_pow_left₀ (show 0≤(b*Cgreen/(2*p))*R^2 by positivity) hSig' 2
  have hc := scalar_shell_actual_Cauchy (μ:=μ) (ν:=ν) E.A₀ E.A E.L E.Y J
    (fun j _=>E.maskedMeanInt j) (fun j _=>E.maskedSqInt j)
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hCard (sum_nonneg fun j _=>
    integral_nonneg fun ω=>mul_nonneg (bothWeight_nonneg E.A₀ E.A ω j) (sq_nonneg _)))
  have hDiv : 0<Ccard*R^d := by positivity
  have heq : R^(4-d)*R^d=R^4 := by rw [←pow_add,show 4-d+d=4 by omega]
  have hk : ((b*Cgreen/(2*p))^2/Ccard)*R^(4-d)*(Ccard*R^d) =
      ((b*Cgreen/(2*p))*R^2)^2 := by
    calc
      _ = ((b*Cgreen/(2*p))^2)*(R^(4-d)*R^d) := by field_simp [hCard0.ne']
      _ = _ := by rw [heq]; ring
  rw [←hk] at hsquare
  exact (le_of_mul_le_mul_right (by simpa only [mul_comm (Ccard*R^d)] using (hsquare.trans hc')) hDiv)

end CaflischScalar
