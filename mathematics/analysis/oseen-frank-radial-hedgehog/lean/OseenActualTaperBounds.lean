import OseenActualFlatBound
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

theorem flatExcessTaper (p : Params) :
    flatExcess p = flatProfile (p.h*p.a) (p.h*p.ap) (p.h^2*p.b) p.ξ := by
  unfold flatExcess flatProfile leadingS G α αt D
  ring

theorem taperFlatBound (p : Params) (K : ℝ) (hK:0≤K)
    (hh : |p.h|≤1) (ha : |p.a|≤K) (hd : |p.ap|≤K) (hb : |p.b|≤K) :
    |flatExcess p|≤flatBound K := by
  rw [flatExcessTaper]
  apply actualFlatBound _ _ _ _ _ hK
  · rw [abs_mul]
    calc
      _ ≤ 1*K := mul_le_mul hh ha (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · rw [abs_mul]
    calc
      _ ≤ 1*K := mul_le_mul hh hd (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · rw [abs_mul,abs_pow]
    have h2 : |p.h|^2≤(1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    calc
      _ ≤ 1^2*K := mul_le_mul h2 hb (abs_nonneg _) (by norm_num)
      _ = _ := by ring

theorem curvatureBound (p : Params) :
    0≤curvature p ∧ curvature p≤8*p.cotθ^2 := by
  have hs : |Real.sin (α p)|^4 ≤ (1:ℝ)^4 :=
    pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 4
  rw [←abs_pow] at hs
  have hs0 : 0≤Real.sin (α p)^4 := by positivity
  rw [abs_of_nonneg hs0] at hs
  constructor
  · unfold curvature; positivity
  · unfold curvature
    have h := mul_le_mul_of_nonneg_right hs (sq_nonneg p.cotθ)
    nlinarith only [h]

def polarParams (h hp : ℝ→ℝ) (a d b bp N θ0 θ : ℝ) : Params :=
  ⟨h θ,hp θ,a,d,b,bp,N*(θ-θ0),Real.cos θ/Real.sin θ⟩
def angularDensity (h hp : ℝ→ℝ) (a d b bp N θ0 θ : ℝ) :=
  Real.sin θ*excess (polarParams h hp a d b bp N θ0 θ) N⁻¹

theorem angularCoreUpper (h hp : ℝ→ℝ) (a d b bp N θ0 l r C η K : ℝ)
    (hN : 0<N) (hK : 0≤K) (hlr:l≤r)
    (ha:|a|≤K) (hd:|d|≤K) (hb:|b|≤K)
    (hs : ∀ θ∈Icc l r, 0≤Real.sin θ)
    (hh : ∀ θ∈Icc l r,h θ=1)
    (hC : ∀ θ∈Icc l r, 8*(Real.cos θ/Real.sin θ)^2 ≤ C)
    (herr : ∀ θ∈Icc l r,
      |excess (polarParams h hp a d b bp N θ0 θ) N⁻¹ -
       (flatExcess (polarParams h hp a d b bp N θ0 θ)+curvature (polarParams h hp a d b bp N θ0 θ))|≤η)
    (hint : IntervalIntegrable (angularDensity h hp a d b bp N θ0) volume l r) :
    (∫ θ in l..r, angularDensity h hp a d b bp N θ0 θ) ≤
      (flatMean a d b+C+η)*(∫ θ in l..r,Real.sin θ)+
      (2*flatBound K*(2*Real.pi)/N)*(2+|r-l|) := by
  let g := fun θ => Real.sin θ * (flatProfile a d b (N*(θ-θ0))+C+η)
  have hg : Continuous g := Real.continuous_sin.mul ((((flatProfile_continuous a d b).comp (by fun_prop)).add continuous_const).add continuous_const)
  have hcomp : ∀ θ∈Icc l r, angularDensity h hp a d b bp N θ0 θ≤g θ := by
    intro θ hθ
    have hE := (abs_le.mp (herr θ hθ)).2
    have hc := (curvatureBound (polarParams h hp a d b bp N θ0 θ)).2.trans (hC θ hθ)
    have hf : flatExcess (polarParams h hp a d b bp N θ0 θ)=flatProfile a d b (N*(θ-θ0)) := by
      rw [flatExcessTaper]; simp [polarParams,hh θ hθ]
    unfold angularDensity g
    apply mul_le_mul_of_nonneg_left _ (hs θ hθ)
    rw [hf] at hE
    linarith only [hE,hc]
  have hI := intervalIntegral.integral_mono_on hlr hint (hg.intervalIntegrable (μ:=volume) l r) hcomp
  have hF := angularWeightedActual a d b (flatBound K) N l r θ0 (flatBound_nonneg K) hN (actualFlatBound K a d b · hK ha hd hb)
  have hF2 := (abs_le.mp hF).2
  have hG : (∫ θ in l..r,g θ)=
      (∫ θ in l..r,Real.sin θ*flatProfile a d b (N*(θ-θ0)))+(C+η)*(∫ θ in l..r,Real.sin θ) := by
    have hf : Continuous (fun θ => Real.sin θ*flatProfile a d b (N*(θ-θ0))) :=
      Real.continuous_sin.mul ((flatProfile_continuous a d b).comp (by fun_prop))
    have hc : Continuous (fun θ => Real.sin θ*(C+η)) := Real.continuous_sin.mul continuous_const
    calc
      _ = ∫ θ in l..r, Real.sin θ*flatProfile a d b (N*(θ-θ0))+Real.sin θ*(C+η) := by
        apply intervalIntegral.integral_congr
        intro θ _; dsimp [g]; ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hf.intervalIntegrable (μ:=volume) l r) (hc.intervalIntegrable (μ:=volume) l r),
          intervalIntegral.integral_mul_const]
        ring
  rw [hG] at hI
  nlinarith only [hI,hF2]

theorem angularTransitionUpper (h hp : ℝ→ℝ) (a d b bp N θ0 l r η K : ℝ)
    (hK : 0≤K) (hη : 0≤η) (hlr:l≤r)
    (ha:|a|≤K) (hd:|d|≤K) (hb:|b|≤K)
    (hs : ∀ θ∈Icc l r, 0≤Real.sin θ)
    (hh : ∀ θ∈Icc l r,|h θ|≤1)
    (hc : ∀ θ∈Icc l r, |Real.cos θ/Real.sin θ|≤1)
    (herr : ∀ θ∈Icc l r,
      |excess (polarParams h hp a d b bp N θ0 θ) N⁻¹ -
       (flatExcess (polarParams h hp a d b bp N θ0 θ)+curvature (polarParams h hp a d b bp N θ0 θ))|≤η)
    (hint : IntervalIntegrable (angularDensity h hp a d b bp N θ0) volume l r) :
    (∫ θ in l..r, angularDensity h hp a d b bp N θ0 θ) ≤ (flatBound K+8+η)*(r-l) := by
  have hpoint : ∀ θ∈Icc l r, angularDensity h hp a d b bp N θ0 θ ≤ flatBound K+8+η := by
    intro θ hθ
    let p := polarParams h hp a d b bp N θ0 θ
    have hf := le_trans (le_abs_self (flatExcess p)) (taperFlatBound p K hK (hh θ hθ) ha hd hb)
    have hc0 := pow_le_pow_left₀ (abs_nonneg _) (hc θ hθ) 2
    rw [←abs_pow,abs_of_nonneg (sq_nonneg _)] at hc0
    have hc1 : curvature p ≤ 8*(Real.cos θ/Real.sin θ)^2 := (curvatureBound p).2
    have he : excess p N⁻¹ - (flatExcess p+curvature p) ≤ η := (abs_le.mp (herr θ hθ)).2
    have hu : excess p N⁻¹ ≤ flatBound K+8+η := by nlinarith only [hf,hc0,hc1,he]
    have hbound : 0≤flatBound K+8+η := by linarith only [flatBound_nonneg K,hη]
    unfold angularDensity
    calc
      _ ≤ Real.sin θ*(flatBound K+8+η) := mul_le_mul_of_nonneg_left hu (hs θ hθ)
      _ ≤ 1*(flatBound K+8+η) := mul_le_mul_of_nonneg_right (Real.sin_le_one θ) hbound
      _ = _ := one_mul _
  have hI := intervalIntegral.integral_mono_on hlr hint intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  simpa only [mul_comm (r-l)] using hI

#print axioms angularCoreUpper
#print axioms angularTransitionUpper
end OseenRecovery
