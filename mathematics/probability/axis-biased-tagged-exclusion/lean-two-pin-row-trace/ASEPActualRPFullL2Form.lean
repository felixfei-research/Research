import ASEPActualLowRPSkewFinal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace (Finset Site) := ⊤

def translatedFormTerm (f g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  star (g B)*(f (successorCloud (tyCloud B))-f (tyCloud B))

def termMajorant (f g:Finset Site→ℂ) (B:Finset Site):ℝ:=
  ‖g B‖^2+‖f (successorCloud (tyCloud B))‖^2+‖f (tyCloud B)‖^2

theorem translatedTerm_bound (f g:Finset Site→ℂ) (B:Finset Site):
    ‖translatedFormTerm f g B‖≤termMajorant f g B:=by
  unfold translatedFormTerm termMajorant
  rw [norm_mul,norm_star]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans
  nlinarith [sq_nonneg (‖g B‖-‖f (successorCloud (tyCloud B))‖),sq_nonneg (‖g B‖-‖f (tyCloud B)‖)]

theorem successorCloud_injective : Function.Injective successorCloud:=fun _ _ h=>by simpa only [predecessor_successor_cloud] using congrArg predecessorCloud h

theorem termMajorant_summable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Summable (termMajorant f g) :=
  (hg.add (hf.comp_injective (successorCloud_injective.comp tyCloudEquiv.injective))).add (hf.comp_injective tyCloudEquiv.injective)

theorem termMajorant_integrable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Integrable (termMajorant f g) Measure.count:=by
  apply integrable_count_iff.mpr
  have h:∀ B,‖termMajorant f g B‖=termMajorant f g B:=by intro B; rw [Real.norm_eq_abs,abs_of_nonneg (by unfold termMajorant;positivity)]
  simp_rw [h];exact termMajorant_summable f g hf hg

theorem translatedTerm_integrable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Integrable (translatedFormTerm f g) Measure.count:=by
  apply integrable_count_iff.mpr
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (translatedTerm_bound f g) (termMajorant_summable f g hf hg)

def actualRPFormL2 (f g:Finset Site→ℂ):ℂ :=
  (∫ B,translatedFormTerm f g B ∂Measure.count)-star (∫ B,translatedFormTerm g f B ∂Measure.count)

theorem count_integral_eq_tsum (u:Finset Site→ℂ) (hu:Integrable u Measure.count):
    (∫ B,u B ∂Measure.count)=∑' B,u B:=by
  rw [integral_countable' hu]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]

theorem actualRPFormL2_finiteLeg (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (S:Finset (Finset Site)) (hs:∀ B∉S,g B=0):
    actualRPFormL2 f g=rForm f g (finiteTranslationSkewDomain S):=by
  unfold actualRPFormL2 rForm shiftedPForm
  rw [count_integral_eq_tsum _ (translatedTerm_integrable f g hf hg),count_integral_eq_tsum _ (translatedTerm_integrable g f hg hf)]
  rw [tsum_eq_sum (s:=finiteTranslationSkewDomain S),tsum_eq_sum (s:=finiteTranslationSkewDomain S)]
  · rfl
  · intro B hB;unfold translatedFormTerm
    have hz:=finiteTranslationDomain_zero g S hs B hB
    simp [hz.2.1,hz.2.2]
  · intro B hB;unfold translatedFormTerm
    simp [(finiteTranslationDomain_zero g S hs B hB).1]

theorem actualRPFormL2_skew (f g:Finset Site→ℂ):actualRPFormL2 g f= -star (actualRPFormL2 f g):=by
  unfold actualRPFormL2;rw [star_sub,star_star];ring

theorem radialCut_l2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (t:ℝ) (ht:0≤t):
    Summable fun B=>‖radialSoft t (g B)‖^2:=by
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ hg
  intro B;rw [radialSoft_norm]
  exact (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mpr (max_le (sub_le_self _ ht) (norm_nonneg _))

theorem radialCut_fullEnergy (n:ℕ) (g:Finset Site→ℂ) (t:ℝ) (ht:0≤t):
    complexExchangeEnergy n (fun B=>radialSoft t (g B))≤complexExchangeEnergy n g:=by
  classical
  unfold complexExchangeEnergy
  apply ENNReal.tsum_le_tsum;intro e;split_ifs
  · exact ENNReal.ofReal_le_ofReal (radialSoft_lipschitz t ht _ _)
  · exact le_rfl

theorem actualRPFormL2_radialTendsto (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (t:ℕ→ℝ) (ht:Tendsto t atTop (𝓝 0)) (hp:∀ k,0≤t k):
    Tendsto (fun k=>actualRPFormL2 f (fun B=>radialSoft (t k) (g B))) atTop (𝓝 (actualRPFormL2 f g)):=by
  let u:ℕ→Finset Site→ℂ:=fun k B=>radialSoft (t k) (g B)
  have hu:∀ B,Tendsto (fun k=>u k B) atTop (𝓝 (g B)):=fun B=>(radialSoft_tendsto (g B)).comp ht
  have hnorm:∀ k B,‖u k B‖^2≤‖g B‖^2:=by
    intro k B;change ‖radialSoft (t k) (g B)‖^2≤_
    rw [radialSoft_norm]
    exact (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mpr (max_le (sub_le_self _ (hp k)) (norm_nonneg _))
  have h1:Tendsto (fun k=>∫ B,translatedFormTerm f (u k) B ∂Measure.count) atTop (𝓝 (∫ B,translatedFormTerm f g B ∂Measure.count)):=by
    apply tendsto_integral_of_dominated_convergence (termMajorant f g) (fun _=>Measurable.of_discrete.aestronglyMeasurable) (termMajorant_integrable f g hf hg)
    · intro k;apply Filter.Eventually.of_forall;intro B
      exact (translatedTerm_bound f (u k) B).trans (by unfold termMajorant;gcongr;exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm k B))
    · apply Filter.Eventually.of_forall;intro B
      unfold translatedFormTerm
      exact (hu B).star.mul tendsto_const_nhds
  have h2:Tendsto (fun k=>∫ B,translatedFormTerm (u k) f B ∂Measure.count) atTop (𝓝 (∫ B,translatedFormTerm g f B ∂Measure.count)):=by
    apply tendsto_integral_of_dominated_convergence (termMajorant g f) (fun _=>Measurable.of_discrete.aestronglyMeasurable) (termMajorant_integrable g f hg hf)
    · intro k;apply Filter.Eventually.of_forall;intro B
      exact (translatedTerm_bound (u k) f B).trans (by unfold termMajorant;gcongr <;> exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm k _))
    · apply Filter.Eventually.of_forall;intro B
      unfold translatedFormTerm
      exact tendsto_const_nhds.mul ((hu (successorCloud (tyCloud B))).sub (hu (tyCloud B)))
  exact h1.sub h2.star

theorem actualLowRPBothL2 (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hgcard:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualRPFormL2 (actualCloudMomentumProjection n hn δ f hf) g‖^2)≤
       (24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
         complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  classical
  let p:=actualCloudMomentumProjection n hn δ f hf
  let t:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hp:∀ k,0<t k:=fun k=>by unfold t;positivity
  have hlim:=actualRPFormL2_radialTendsto p g (actualProjection_l2 n hn δ f hf) hg t ht (fun k=>(hp k).le)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hlim.norm.pow 2))
  filter_upwards with k
  let F:=level_set_finite g hg (t k) (hp k)
  let u:Finset Site→ℂ:=fun B=>radialSoft (t k) (g B)
  have hs:∀ B∉F.toFinset,u B=0:=by
    intro B hB
    have hle:‖g B‖≤t k:=le_of_not_gt (fun h=>hB (F.mem_toFinset.mpr h))
    apply norm_eq_zero.mp
    unfold u
    rw [radialSoft_norm,max_eq_right (sub_nonpos.mpr hle)]
  have hc:∀ B∈F.toFinset,B.card=n:=by
    intro B hB;by_contra he
    have hgt:=F.mem_toFinset.mp hB
    change t k<‖g B‖ at hgt
    rw [hgcard B he,norm_zero] at hgt
    linarith [hp k]
  change ENNReal.ofReal (‖actualRPFormL2 p u‖^2)≤_
  rw [actualRPFormL2_finiteLeg p u (actualProjection_l2 n hn δ f hf) (radialCut_l2 g hg _ (hp k).le) F.toFinset hs]
  exact (actualLowRPSkewCubic n hn δ hd0 hd f u hf F.toFinset hc hs).trans
    (mul_le_mul' (mul_le_mul_left' (radialCut_fullEnergy n g _ (hp k).le) _) le_rfl)

#print axioms actualRPFormL2_finiteLeg
#print axioms actualLowRPBothL2
end
end ASEPTwoPin
