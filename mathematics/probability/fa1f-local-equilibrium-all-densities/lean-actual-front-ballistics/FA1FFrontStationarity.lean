import FA1FFrontGeneratorDerivative
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma continuous_of_prefixObservable {f : State→ℝ} {m : ℕ} (hm : prefixObservable m f) :
    Continuous f := by
  have E : f=(fun u : FiniteState m=>f (extendState m u)) ∘ restrictState m := by
    funext x
    exact (hm _ _ (fun i hi=>extend_restrict_eq x hi)).symm
  rw [E]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i=>(continuous_apply i.val))

def StationaryFront (q : ℝ) (ρ : Measure State) : Prop :=
  ∀ (hq : 0≤q) (hQ : q≤1) (t : ℝ) (ht : 0≤t) (f : FrontContinuumObs),
    (∫ x,actualFrontOperator hq hQ ht f x ∂ρ)=∫ x,f x ∂ρ

/-- The actual limiting semigroup stationarity implies the literal generator identity
on each prefix, with no extra Markov-generator-domain assumption. -/
theorem actual_stationary_front_cylinder_identity (m : ℕ) {q : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (f : FrontContinuumObs) (hm : prefixObservable m f) :
    (∫ x,frontGenerator m q f x ∂ρ)=0 := by
  obtain ⟨K,hK,H⟩ := actual_front_generator_uniform_expansion m hq hQ f hm
  let g := BoundedContinuousFunction.mkOfCompact
    ⟨frontGenerator m q f,continuous_of_prefixObservable (frontGenerator_prefix m q f hm)⟩
  let L := ∫ x,g x ∂ρ
  have hg : Integrable g ρ := g.integrable _
  have hf : Integrable f ρ := f.integrable _
  have HQ (t : ℝ) (ht : 0<t) (hT : t≤1/4) : |L|≤K*t := by
    let F := actualFrontOperator hq hQ ht.le f
    have hF : Integrable F ρ := F.integrable _
    have hFG : Integrable (fun x=>F x-f x-t*g x) ρ := (hF.sub hf).sub (hg.const_mul t)
    have HI : |∫ x,F x-f x-t*g x ∂ρ|≤K*t^2 := by
      apply abs_integral_le_integral_abs.trans
      have HZ : ∀ x, |F x-f x-t*g x|≤K*t^2 := H t ht.le hT
      have HH := integral_mono hFG.abs (integrable_const (K*t^2)) HZ
      simpa only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] using HH
    have HX : Integrable (fun x=>F x-f x) ρ := hF.sub hf
    rw [integral_sub HX (hg.const_mul t), integral_sub hF hf, integral_const_mul] at HI
    have S : (∫ x,F x ∂ρ)=∫ x,f x ∂ρ := hρ hq hQ t ht.le f
    rw [S,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht.le] at HI
    change t*|L|≤K*t^2 at HI
    apply le_of_mul_le_mul_left ?_ ht
    exact HI.trans_eq (by ring)
  let T (n : ℕ) : ℝ := (1/4)*((n+1:ℕ):ℝ)⁻¹
  have HC (n : ℕ) : |L|≤K*T n := by
    apply HQ (T n) (by unfold T; positivity)
    have H1 : ((n+1:ℕ):ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤n+1 by omega))
    exact (mul_le_mul_of_nonneg_left H1 (by norm_num : 0≤(1/4:ℝ))).trans_eq (by ring)
  have HLT : Tendsto (fun n=>K*T n) atTop (𝓝 0) := by
    simpa [T] using
      ((tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul (1/4:ℝ)).const_mul K
  have HZ : |L|≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds HLT HC
  exact abs_eq_zero.mp (le_antisymm HZ (abs_nonneg _))

#print axioms actual_stationary_front_cylinder_identity
end FA1FFront
