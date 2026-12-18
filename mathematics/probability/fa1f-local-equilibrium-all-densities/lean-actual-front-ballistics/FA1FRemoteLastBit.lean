import FA1FRemoteConditionalLimit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
open scoped BigOperators
noncomputable section
namespace FA1FFront

/-- Binary conditional entropy times total mass, extended continuously
to both coordinate axes and the zero pair. First coordinate is vacancy. -/
def entropyPair (q a b : ℝ) : ℝ :=
  a*Real.log a+b*Real.log b-(a+b)*Real.log (a+b)-a*Real.log q-b*Real.log (1-q)

lemma continuous_entropyPair (q : ℝ) : Continuous (fun x : ℝ × ℝ => entropyPair q x.1 x.2) := by
  unfold entropyPair
  exact (((Real.continuous_mul_log.comp continuous_fst).add
    (Real.continuous_mul_log.comp continuous_snd)).sub
    (Real.continuous_mul_log.comp (continuous_fst.add continuous_snd))).sub
    (continuous_fst.mul continuous_const) |>.sub (continuous_snd.mul continuous_const)

lemma entropyPair_exact {q a b : ℝ} (hq : 0<q) (hQ : q<1) (ha : 0<a) (hb : 0<b) :
    entropyPair q a b = (a+b) * (a/(a+b)*Real.log (a/(a+b)/q) +
      b/(a+b)*Real.log (b/(a+b)/(1-q))) := by
  have h := (add_pos ha hb).ne'
  unfold entropyPair
  rw [Real.log_div (div_ne_zero ha.ne' h) hq.ne', Real.log_div (div_ne_zero hb.ne' h)
    (sub_pos.mpr hQ).ne', Real.log_div ha.ne' h, Real.log_div hb.ne' h]
  field_simp
  ring

lemma entropyPair_ref_scaled {q k : ℝ} (hq : 0<q) (hQ : q<1) (hk : 0≤k) :
    entropyPair q (k*q) (k*(1-q))=0 := by
  by_cases H : k=0
  · simp [entropyPair,H]
  have h : 0<k := lt_of_le_of_ne hk (Ne.symm H)
  rw [entropyPair_exact hq hQ (mul_pos h hq) (mul_pos h (sub_pos.mpr hQ))]
  rw [show k*q+k*(1-q)=k by ring]
  field_simp
  simp

lemma entropyPair_healthy (q w : ℝ) : entropyPair q 0 w = -Real.log (1-q)*w := by
  simp [entropyPair]
  ring

def lastBitEntropy {l : ℕ} (q : ℝ) (π : FiniteState (l+1) → ℝ) : ℝ :=
  ∑ u : FiniteState l, entropyPair q (π (Fin.snoc u true)) (π (Fin.snoc u false))

lemma continuous_lastBitEntropy {l : ℕ} (q : ℝ) :
    Continuous (lastBitEntropy (l:=l) q) := by
  unfold lastBitEntropy
  apply continuous_finset_sum
  intro u _
  have h₁ : Continuous (fun π : FiniteState (l+1) → ℝ => π (Fin.snoc u true)) := continuous_apply _
  have h₂ : Continuous (fun π : FiniteState (l+1) → ℝ => π (Fin.snoc u false)) := continuous_apply _
  exact (continuous_entropyPair q).comp (h₁.prodMk h₂)

lemma snoc_true_not_healthy {l : ℕ} (u : FiniteState l) :
    Fin.snoc u true ≠ (healthyBlock : FiniteState (l+1)) := by
  intro h
  have H := congrFun h (Fin.last l)
  simp [healthyBlock] at H

lemma snoc_false_healthy_iff {l : ℕ} (u : FiniteState l) :
    Fin.snoc u false = (healthyBlock : FiniteState (l+1)) ↔ u=healthyBlock := by
  constructor
  · intro h
    funext j
    have H := congrFun h j.castSucc
    simpa [healthyBlock] using H
  · rintro rfl
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [healthyBlock]

lemma healthy_reference (l : ℕ) (q : ℝ) :
    prefixReference q (healthyBlock : FiniteState l)=(1-q)^l := by
  simp [prefixReference,healthyBlock,proposalWeight]

theorem lastBitEntropy_true_mixture (l : ℕ) {q w : ℝ}
    (hq : 0<q) (hQ : q<1) (hW : w≤1) :
    (lastBitEntropy (l:=l) q (remoteMixture q w)) =
    entropyPair q ((1-w)*(1-q)^l*q/(1-(1-q)^(l+1))) w := by
  classical
  unfold lastBitEntropy
  rw [Finset.sum_eq_single (healthyBlock : FiniteState l)]
  · unfold remoteMixture
    rw [if_neg (snoc_true_not_healthy _),if_pos ((snoc_false_healthy_iff _).mpr rfl)]
    rw [prefixReference_snoc,healthy_reference,healthy_reference]
    simp [proposalWeight,mul_assoc]
  · intro u _ hu
    unfold remoteMixture
    rw [if_neg (snoc_true_not_healthy _),if_neg (fun H => hu ((snoc_false_healthy_iff _).mp H)),
      prefixReference_snoc,prefixReference_snoc]
    simp only [proposalWeight,if_true,Bool.false_eq_true,if_false]
    have H0 := (nonempty_product_mass_pos l hq hQ)
    let k := (1-w)*prefixReference q u/(1-prefixReference q (healthyBlock : FiniteState (l+1)))
    have hk : 0≤k := div_nonneg (mul_nonneg (sub_nonneg.mpr hW)
      (prefixReference_pos hq hQ u).le) H0.le
    convert entropyPair_ref_scaled hq hQ hk using 2 <;> dsimp [k] <;> ring
  · intro H
    exact False.elim (H (Finset.mem_univ _))

#print axioms lastBitEntropy_true_mixture

/-- The last bit in the exact comparison mixture contributes the healthy
mass times theta, up to a uniform vanishing error as block length grows. -/
theorem mixture_lastBitEntropy_uniform {q : ℝ} (hq : 0<q) (hQ : q<1)
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ l : ℕ in Filter.atTop, ∀ w ∈ Set.Icc (0:ℝ) 1,
    |lastBitEntropy (l:=l) q (remoteMixture q w) - FA1F.theta (1-q) * w| < ε := by
  let K : Set (ℝ × ℝ) := Set.Icc (0,0) (1,1)
  have hK : IsCompact K := isCompact_Icc
  have HC := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_entropyPair q).continuousOn) ε hε
  obtain ⟨δ,hδ,H⟩ := HC
  have hp : 0<1-q := sub_pos.mpr hQ
  have hP : 1-q<1 := by linarith
  have Hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hP).eventually_lt_const hδ
  filter_upwards [Hpow] with l hl w hw
  let z := (1-w)*(1-q)^l*q/(1-(1-q)^(l+1))
  have Hd : q ≤ 1-(1-q)^(l+1) := by
    have Hp : (1-q)^l ≤ 1 := pow_le_one₀ hp.le hP.le
    rw [pow_succ]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr Hp)]
  have hz : 0≤z := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (pow_nonneg hp.le l)) hq.le) (hq.le.trans Hd)
  have hz' : z ≤ (1-q)^l := by
    apply (div_le_iff₀ (hq.trans_le Hd)).mpr
    have H0 : 0≤(1-q)^l := pow_nonneg hp.le _
    calc
      _ ≤ (1-q)^l*q := by
        rw [mul_assoc]
        simpa using mul_le_of_le_one_left (mul_nonneg H0 hq.le) (show 1-w≤1 by linarith [hw.1])
      _ ≤ _ := mul_le_mul_of_nonneg_left Hd H0
  have Hmem : (z,w)∈K := ⟨⟨hz,hw.1⟩,⟨hz'.trans (pow_le_one₀ hp.le hP.le),hw.2⟩⟩
  have Hmem' : ((0:ℝ),w)∈K := ⟨⟨le_rfl,hw.1⟩,⟨zero_le_one,hw.2⟩⟩
  have Hdist : dist (z,w) (0,w) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hz,max_eq_left hz]
    exact hz'.trans_lt hl
  have E := H (z,w) Hmem (0,w) Hmem' Hdist
  rw [lastBitEntropy_true_mixture l hq hQ hw.2]
  rw [entropyPair_healthy q w] at E
  exact E

#print axioms mixture_lastBitEntropy_uniform
end FA1FFront
