import OseenActualMainTheorem
open Set Real MeasureTheory
noncomputable section
namespace OseenRecovery

theorem frankTwistAffine (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (k:ℝ) :
    frankEnergy u J ![1,k,8]=frankEnergy u J ![1,0,8]+k*(∫ y in euclideanUnitBall,(vdot (u y) (curl3 (J y)))^2) := by
  unfold frankEnergy
  simp only [show (![1,k,8]:Fin 3→ℝ) 0=1 by rfl,show (![1,k,8]:Fin 3→ℝ) 1=k by rfl,show (![1,k,8]:Fin 3→ℝ) 2=8 by rfl,
    show (![1,0,8]:Fin 3→ℝ) 0=1 by rfl,show (![1,0,8]:Fin 3→ℝ) 1=0 by rfl,show (![1,0,8]:Fin 3→ℝ) 2=8 by rfl]
  ring

theorem actualSmallTwistInterval :
    ∃ (u:Vec3→Vec3) (J:Vec3→Fin 3→Fin 3→ℝ) (ε:ℝ),0<ε ∧ H1Data u J ∧
      (∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (u y) (u y)=1) ∧
      (∀ y:Vec3,y≠0→ContinuousAt u y) ∧ (∀ y:Vec3,radius y=1→u y=y) ∧
      frankEnergy u J ![1,0,8]<16*Real.pi ∧
      (∀ k:ℝ,0<k→k<ε→frankEnergy u J ![1,k,8]<16*Real.pi ∧ 0<stabilityMargin ![1,k,8]) := by
  obtain ⟨u,J,hu,hunit,hcont,ht,hE,_,_⟩:=actualFiniteStrictH1Competitor
  let q:=∫ y in euclideanUnitBall,(vdot (u y) (curl3 (J y)))^2
  let Δ:=16*Real.pi-frankEnergy u J ![1,0,8]
  have hΔ:0<Δ:=sub_pos.mpr hE
  let ε:=Δ/(1+|q|)
  have hε:0<ε:=div_pos hΔ (by positivity)
  refine ⟨u,J,ε,hε,hu,hunit,hcont,ht,hE,?_⟩
  intro k hk hk'
  constructor
  · rw [frankTwistAffine]
    have hh := (lt_div_iff₀ (by positivity : 0<1+|q|)).mp hk'
    change frankEnergy u J ![1,0,8]+k*q<16*Real.pi
    nlinarith only [hh,mul_nonneg hk.le (sub_nonneg.mpr (le_abs_self q)),hΔ,hk]
  · unfold stabilityMargin
    simp only [show (![1,k,8]:Fin 3→ℝ) 0=1 by rfl,show (![1,k,8]:Fin 3→ℝ) 1=k by rfl,show (![1,k,8]:Fin 3→ℝ) 2=8 by rfl]
    linarith

#print axioms actualSmallTwistInterval
end OseenRecovery
