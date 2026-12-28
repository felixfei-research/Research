import LuRowlettActualPotentialSplit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem addRpowBound (p a b:ℝ) (hp:0≤p) (ha:0≤a) (hb:0≤b) :
    (a+b)^p≤2^p*(a^p+b^p) := by
  calc
    _≤(2*max a b)^p:=Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b,le_max_right a b]) hp
    _=2^p*(max a b)^p:=Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total a b with h|h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

theorem expErrorPerturbBound (p x e M:ℝ) (hp:1≤p) (hM:|e|≤M) :
    expErrorPower p (x+e)≤2^p*(Real.exp (2*p*M)*expErrorPower p x+(2*M*Real.exp (2*M))^p) := by
  have hp0:0≤p:=by linarith
  have hM0:0≤M:=(abs_nonneg e).trans hM
  have he:Real.exp (2*(x+e))-1=Real.exp (2*e)*(Real.exp (2*x)-1)+(Real.exp (2*e)-1):=by
    rw [show 2*(x+e)=2*e+2*x by ring,Real.exp_add]; ring
  have ha:|Real.exp (2*(x+e))-1|≤Real.exp (2*M)*|Real.exp (2*x)-1|+2*M*Real.exp (2*M):=by
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg (2*e))]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [le_abs_self e])) (abs_nonneg _)
    · exact (expTwoErrorSmall e).trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity))
  unfold expErrorPower
  calc
    _≤(Real.exp (2*M)*|Real.exp (2*x)-1|+2*M*Real.exp (2*M))^p:=Real.rpow_le_rpow (abs_nonneg _) ha hp0
    _≤2^p*((Real.exp (2*M)*|Real.exp (2*x)-1|)^p+(2*M*Real.exp (2*M))^p):=addRpowBound _ _ _ hp0 (by positivity) (by positivity)
    _=_:=by rw [Real.mul_rpow (Real.exp_nonneg _) (abs_nonneg _),←Real.exp_mul]; ring_nf

theorem expErrorPowerContinuous (p:ℝ) (hp:1≤p) : Continuous (expErrorPower p) := by
  unfold expErrorPower
  exact (Real.continuous_rpow_const (by linarith)).comp ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).abs

theorem uniformPerturbLp {ι:Type*} {l:Filter ι} (p:ℝ) (hp:1≤p)
    (V E:ι→ℂ→ℝ) (M:ι→ℝ)
    (hV:∀ i,AEStronglyMeasurable (V i) annulusMeasure)
    (hE:∀ i,AEStronglyMeasurable (E i) annulusMeasure)
    (hM:∀ᶠ i in l,∀ᵐ w∂annulusMeasure,|E i w|≤M i)
    (hMt:Tendsto M l (𝓝 0))
    (hVi:∀ᶠ i in l,Integrable (fun w=>expErrorPower p (V i w)) annulusMeasure)
    (hVt:Tendsto (fun i=>∫ w,expErrorPower p (V i w) ∂annulusMeasure) l (𝓝 0)) :
    (∀ᶠ i in l,Integrable (fun w=>expErrorPower p (V i w+E i w)) annulusMeasure) ∧
    Tendsto (fun i=>∫ w,expErrorPower p (V i w+E i w) ∂annulusMeasure) l (𝓝 0) := by
  letI:IsFiniteMeasure annulusMeasure:=⟨by simpa using annulusFinite.lt_top⟩
  let g:=fun i w=>2^p*(Real.exp (2*p*M i)*expErrorPower p (V i w)+(2*M i*Real.exp (2*M i))^p)
  have hG:∀ᶠ i in l,Integrable (g i) annulusMeasure:=hVi.mono (fun i hi=>((hi.const_mul _).add (integrable_const _)).const_mul _)
  have hB:∀ᶠ i in l,∀ᵐ w∂annulusMeasure,expErrorPower p (V i w+E i w)≤g i w:=
    hM.mono (fun i hi=>hi.mono (fun w hw=>expErrorPerturbBound p _ _ _ hp hw))
  have hI:∀ᶠ i in l,Integrable (fun w=>expErrorPower p (V i w+E i w)) annulusMeasure:=(hG.and hB).mono (fun i hi=>
    hi.1.mono' ((expErrorPowerContinuous p hp).comp_aestronglyMeasurable ((hV i).add (hE i)))
      (hi.2.mono (fun w hw=>by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤expErrorPower p (V i w+E i w) from Real.rpow_nonneg (abs_nonneg _) _)]; exact hw)))
  refine ⟨hI,?_⟩
  have hExp:Tendsto (fun i=>Real.exp (2*p*M i)) l (𝓝 1):=by
    simpa using Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hMt : Tendsto (fun i=>(2*p)*M i) l (𝓝 ((2*p)*0)))
  have hZero:Tendsto (fun i=>(2*M i*Real.exp (2*M i))^p) l (𝓝 0):=by
    have h1:Tendsto (fun i=>2*M i) l (𝓝 0):=by simpa using tendsto_const_nhds.mul hMt
    have h2:Tendsto (fun i=>Real.exp (2*M i)) l (𝓝 1):=by simpa using Real.continuous_exp.continuousAt.tendsto.comp h1
    have h3:Tendsto (fun i=>2*M i*Real.exp (2*M i)) l (𝓝 0):=by simpa using h1.mul h2
    simpa [Real.zero_rpow (show p≠0 by linarith)] using (Real.continuous_rpow_const (show 0≤p by linarith)).continuousAt.tendsto.comp h3
  have hBoundT:Tendsto (fun i=>2^p*(Real.exp (2*p*M i)*(∫ w,expErrorPower p (V i w) ∂annulusMeasure)+
      annulusMeasure.real univ*(2*M i*Real.exp (2*M i))^p)) l (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul ((hExp.mul hVt).add (tendsto_const_nhds.mul hZero)))
  have hBoundAE:∀ᶠ i in l,(∫ w,expErrorPower p (V i w+E i w) ∂annulusMeasure)≤
      2^p*(Real.exp (2*p*M i)*(∫ w,expErrorPower p (V i w) ∂annulusMeasure)+
      annulusMeasure.real univ*(2*M i*Real.exp (2*M i))^p):=by
    filter_upwards [hI,hG,hVi,hB] with i hi hg hv hb
    apply (integral_mono_ae hi hg hb).trans_eq
    unfold g
    rw [integral_const_mul, integral_add (hv.const_mul _) (integrable_const _), integral_const_mul,integral_const,smul_eq_mul]
  apply squeeze_zero' _ hBoundAE hBoundT
  exact Eventually.of_forall (fun i=>integral_nonneg (fun _=>Real.rpow_nonneg (abs_nonneg _) _))

#print axioms uniformPerturbLp
end
end LuRowlettLogPotential
