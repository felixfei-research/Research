import GibbsDLRFiniteLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

noncomputable def generalPairFieldTerm (a : ℕ→ℝ) (z : ℤ) (r : ℕ) (x : Configuration) : ℝ :=
  2*a r*(GibbsFlip.spin (x (z+r)) + GibbsFlip.spin (x (z-r)))
theorem generalPairFieldTerm_norm (a : ℕ→ℝ) (z : ℤ) (r : ℕ) (x : Configuration) :
    ‖generalPairFieldTerm a z r x‖≤4*|a r| := by
  rw [generalPairFieldTerm, Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hb : |GibbsFlip.spin (x (z+r))+GibbsFlip.spin (x (z-r))|≤2 :=
    (abs_add_le _ _).trans (by linarith [spin_abs_le_one (x (z+r)),spin_abs_le_one (x (z-r))])
  calc
    _ ≤ 2*|a r| *2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem generalPairFieldTerm_continuous (a : ℕ→ℝ) (z : ℤ) (r : ℕ) :
    Continuous (generalPairFieldTerm a z r) :=
  continuous_const.mul
    (((continuous_of_discreteTopology : Continuous GibbsFlip.spin).comp (continuous_apply _)).add
     ((continuous_of_discreteTopology : Continuous GibbsFlip.spin).comp (continuous_apply _)))
noncomputable def generalPairKernel (a : ℕ→ℝ) (z : ℤ) (x : Configuration) : ℝ :=
  logistic (∑' r, generalPairFieldTerm a z r x)
theorem generalPairField_uniform (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (z : ℤ) :
    TendstoUniformly
      (fun k (x : Configuration) => ∑ r ∈ Finset.range (k+1), generalPairFieldTerm a z r x)
      (fun x => ∑' r, generalPairFieldTerm a z r x) atTop := by
  have h := tendstoUniformly_tsum_nat (ha.mul_left 4) (generalPairFieldTerm_norm a z)
  intro u hu
  exact (tendsto_add_atTop_nat 1).eventually (h u hu)
theorem generalPairKernel_continuous (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (z : ℤ) :
    Continuous (generalPairKernel a z) := by
  have h := (generalPairField_uniform a ha z).continuous (Eventually.of_forall
    (fun k => continuous_finset_sum _ (fun r _=>generalPairFieldTerm_continuous a z r)))
  exact logistic_Lipschitz_quarter.continuous.comp h

theorem finitePairKernel_uniform (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (z : ℤ) :
    TendstoUniformly (fun k=>infiniteFinitePairKernel (fun r : Fin (k+1) => a r.val) z)
      (generalPairKernel a z) atTop := by
  have h := logistic_Lipschitz_quarter.uniformContinuous.comp_tendstoUniformly
     (generalPairField_uniform a ha z)
  have hE (k : ℕ) :
      (logistic ∘ fun x => ∑ r ∈ Finset.range (k+1), generalPairFieldTerm a z r x) =
        infiniteFinitePairKernel (fun r : Fin (k+1)=>a r.val) z := by
    funext x
    simp only [Function.comp_apply,infiniteFinitePairKernel]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  simpa only [hE,generalPairKernel,Function.comp_apply] using h

noncomputable def generalPairHeatBathTest (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (z : ℤ) (g : Cc) : Cc := by
  let P := generalPairKernel a z
  let G := fun x : Configuration => P x*g (update x z true)+(1-P x)*g (update x z false)
  have hup (b : Bool) : Continuous (fun x : Configuration => update x z b) := by
    apply continuous_pi
    intro j
    by_cases hj : j=z
    · subst j
      simpa using (continuous_const : Continuous (fun _ : Configuration => b))
    · simpa only [update_of_ne hj] using (continuous_apply j : Continuous (fun x : Configuration=>x j))
  have hp : Continuous P := generalPairKernel_continuous a ha z
  exact ⟨⟨G,(hp.mul (g.continuous.comp (hup true))).add
    ((continuous_const.sub hp).mul (g.continuous.comp (hup false)))⟩,
    HasCompactSupport.of_compactSpace _⟩
end GibbsFit.Binary

