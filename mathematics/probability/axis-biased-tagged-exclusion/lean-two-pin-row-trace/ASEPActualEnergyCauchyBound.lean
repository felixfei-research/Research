import ASEPActualRPBilinearity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualEnergy_split (n:ℕ) (f g:Finset Site→ℂ):
    complexExchangeEnergy n f≤2*(complexExchangeEnergy n (fun B=>f B-g B)+complexExchangeEnergy n g):=by
  classical
  unfold complexExchangeEnergy
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro e
  split_ifs with he
  · let a:=f e.2-g e.2-(f (swapSet e.1.1 e.1.2 e.2)-g (swapSet e.1.1 e.1.2 e.2))
    let b:=g e.2-g (swapSet e.1.1 e.1.2 e.2)
    have h:f e.2-f (swapSet e.1.1 e.1.2 e.2)=a+b:=by unfold a b;ring
    rw [h]
    change ENNReal.ofReal (‖a+b‖^2) ≤ 2*(ENNReal.ofReal (‖a‖^2)+ENNReal.ofReal (‖b‖^2))
    have he:‖a+b‖^2≤2*(‖a‖^2+‖b‖^2):=by
      apply ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)).trans
      nlinarith [sq_nonneg (‖a‖-‖b‖)]
    have h:=ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    simpa only [show ENNReal.ofReal (2:ℝ)=2 by norm_num] using h
  · simp

def actualEnergyCauchy (n:ℕ) (f:ℕ→Finset Site→ℂ):Prop:=
  ∀ ε>0,∃ N:ℕ,∀ i≥N,∀ j≥N,complexExchangeEnergy n (fun B=>f i B-f j B)≤ENNReal.ofReal (ε^2)

theorem actualEnergyCauchy_tail_bound (n:ℕ) (f:ℕ→Finset Site→ℂ)
    (hc:actualEnergyCauchy n f) (hfinite:∀ k,complexExchangeEnergy n (f k)≠⊤):
    ∃ M:ℝ,0≤M ∧ ∃ N:ℕ,∀ i≥N,complexExchangeEnergy n (f i)≤ENNReal.ofReal (M^2):=by
  obtain ⟨N,hN⟩:=hc 1 zero_lt_one
  let E:=complexExchangeEnergy n (f N)
  let M:=√(2*(1+E.toReal))
  have hM:0≤M:=Real.sqrt_nonneg _
  have hMsq:M^2=2*(1+E.toReal):=Real.sq_sqrt (by positivity)
  refine ⟨M,hM,N,?_⟩
  intro i hi
  have hh:=hN i hi N le_rfl
  apply (actualEnergy_split n (f i) (f N)).trans
  calc
    _ ≤ 2*(ENNReal.ofReal ((1:ℝ)^2)+E):=mul_le_mul_left' (add_le_add hh le_rfl) _
    _ = ENNReal.ofReal (M^2):=by
      rw [hMsq,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hfinite N)]
      simp [E]

theorem actualRPRealEnergyBound (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfcard:∀ B,B.card≠n→f B=0) (hgcard:∀ B,B.card≠n→g B=0)
    (a b:ℝ) (ha:0≤a) (hb:0≤b)
    (haE:complexExchangeEnergy n f≤ENNReal.ofReal (a^2)) (hbE:complexExchangeEnergy n g≤ENNReal.ofReal (b^2)):
    ‖actualRPFormL2 f g‖≤20000*(n:ℝ)*a*b:=by
  have h:=actualUnrestrictedRPBothL2 n hn f g hf hg hfcard hgcard
  have hC:(24+9*(4608:ℝ≥0∞)^2)≤(20000:ℝ≥0∞)^2:=by norm_num
  have hh:=h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' hC le_rfl) hbE) haE)
  have hq:(20000:ℝ≥0∞)^2*(n:ℝ≥0∞)^2*ENNReal.ofReal (b^2)*ENNReal.ofReal (a^2)=ENNReal.ofReal ((20000*(n:ℝ)*a*b)^2):=by
    rw [mul_pow,mul_pow,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤20000) 2,ENNReal.ofReal_pow (Nat.cast_nonneg n) 2,ENNReal.ofReal_natCast]
    norm_num
    ring
  rw [hq] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh

#print axioms actualEnergy_split
#print axioms actualEnergyCauchy_tail_bound
#print axioms actualRPRealEnergyBound
end
end ASEPTwoPin
