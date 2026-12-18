import GibbsWrappingKernel
open scoped BigOperators ENNReal
open Function Set MeasureTheory
namespace GibbsFit.Binary
variable {k n : ℕ}
local notation "N" => n+k+1
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem periodicThermalLaw_integral (f : Block k→ℝ) (g : Cc) :
    (∫ x,g x ∂periodicThermalLaw f n) =
      (∑ u : Word (Fin N), thermalWeight f n u*(∑ i : Fin N, g (cyclicEmbedding u i))) /
      (N:ℝ) := by
  rw [periodicThermalLaw,Measure.sum_fintype,integral_finset_sum_measure]
  · simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (thermalWeight_nonneg f n _),smul_eq_mul]
    have h (u : Word (Fin N)) : (∫ x,g x ∂periodicLaw u) = (∑ i, g (cyclicEmbedding u i))/(N:ℝ) := by
      unfold periodicLaw
      rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
      have hm := integral_map (μ:=(Measure.count : Measure (Fin N))) (cyclicEmbedding_measurable u).aemeasurable g.continuous.aestronglyMeasurable
      change (∫ x,g x ∂Measure.map (cyclicEmbedding u) (Measure.count : Measure (Fin N))) =
        (∫ i,g (cyclicEmbedding u i) ∂(Measure.count : Measure (Fin N))) at hm
      rw [hm,integral_count]
      rw [div_eq_mul_inv,mul_comm]
      norm_cast
    simp_rw [h,← mul_div_assoc,← Finset.sum_div]
  · intro u _
    exact (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).smul_measure
      ENNReal.ofReal_ne_top

theorem finite_heat_bath_invariant_expectation (w : Word (Fin N)→ℝ) (hw : ∀ x,0<w x)
    (i : Fin N) (g : Word (Fin N)→ℝ) :
    (∑ x, w x * (∑ b, wordCoin (plusKernel w i x) b * g (update x i b))) = ∑ x,w x*g x := by
  classical
  have hs (x : Word (Fin N)) : (∑ b, wordCoin (plusKernel w i x) b * g (update x i b)) =
      ∑ y, gibbsHeatBath w i x y * g y := by
    simp_rw [gibbsHeatBath_coin w hw,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp [ite_mul]
  simp_rw [hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [actual_gibbsHeatBath_weight_invariant w hw]

noncomputable def finitePairHeatBathTest (a : Fin (k+1)→ℝ) (z : ℤ) (g : Cc) : Cc := by
  let P := infiniteFinitePairKernel a z
  let H := fun x : Configuration => P x*g (update x z true)+(1-P x)*g (update x z false)
  have hup (b : Bool) : Continuous (fun x : Configuration => update x z b) := by
    apply continuous_pi
    intro j
    by_cases hj : j=z
    · subst j
      simpa using (continuous_const : Continuous (fun _ : Configuration => b))
    · simpa only [update_of_ne hj] using (continuous_apply j : Continuous (fun x : Configuration=>x j))
  have hp : Continuous P := by
    unfold P infiniteFinitePairKernel logistic
    have hg : Continuous (fun x : Configuration =>
        ∑ r : Fin (k+1), 2*a r * (GibbsFlip.spin (x (z+r.val)) + GibbsFlip.spin (x (z-r.val)))) := by
      apply continuous_finset_sum
      intro r _
      exact continuous_const.mul
        (((continuous_of_discreteTopology : Continuous GibbsFlip.spin).comp (continuous_apply _)).add
         ((continuous_of_discreteTopology : Continuous GibbsFlip.spin).comp (continuous_apply _)))
    have he := Real.continuous_exp.comp hg
    exact he.div (continuous_const.add he) (fun _=>by positivity)
  have hh : Continuous H := (hp.mul (g.continuous.comp (hup true))).add
    ((continuous_const.sub hp).mul (g.continuous.comp (hup false)))
  exact ⟨⟨H,hh⟩,HasCompactSupport.of_compactSpace _⟩

theorem actual_periodic_site_update_for_local_tests (a : Fin (k+1)→ℝ) (ha : a 0=0)
    (z : ℤ) (S : Finset ℤ) (hwrap : ∀ j∈S, |j-z|<(N:ℤ)) (g : Cc)
    (hg : ∀ x y : Configuration, (∀ j∈S,x j=y j) → g x=g y) :
    (∫ x,finitePairHeatBathTest a z g x ∂periodicThermalLaw (finitePairPotential a) n) =
      ∫ x,g x ∂periodicThermalLaw (finitePairPotential a) n := by
  classical
  rw [periodicThermalLaw_integral,periodicThermalLaw_integral]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let W := thermalWeight (finitePairPotential a) n
  have hp : ∀ x,0<W x := fun x => div_pos (Real.exp_pos _) (cycZ_pos (cyclicEnergy _))
  have hh := finite_heat_bath_invariant_expectation W hp (i+castOffset N z)
    (fun u=>g (cyclicEmbedding u i))
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [Fintype.sum_bool]
  simp only [wordCoin]
  have hp' := actual_infiniteFinitePairKernel_on_periodic a ha z i u
  rw [hp']
  have he (b : Bool) : g (cyclicEmbedding (update u (i+castOffset N z) b) i) =
      g (update (cyclicEmbedding u i) z b) :=
    hg _ _ (fun j hj => cyclicEmbedding_update_local u i z j (hwrap j hj) b)
  rw [he,he]
  rfl

#print axioms actual_periodic_site_update_for_local_tests
end GibbsFit.Binary

