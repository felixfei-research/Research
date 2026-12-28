import ASEPActualScalarLogTrace
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualMarginalFinite (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1)
    (hM:actualFiberMass n f≠⊤):
    ∀ x:Site,actualFiberPairSq n f x≠⊤:=by
  intro x
  apply ne_top_of_le_ne_top _ (actualFiberPairSq_le_mass n hn χ f hf hc x)
  exact ENNReal.mul_ne_top (by finiteness) hM

def actualRelativeMarginal (n:ℕ) (f:Finset Site→ℂ) (h:∀ x,actualFiberPairSq n f x≠⊤) (x:Site):ℝ:=
  ‖actualFiberPairVec n f x (h x)‖

theorem actualMarginalSq (n:ℕ) (f:Finset Site→ℂ) (h:∀ x,actualFiberPairSq n f x≠⊤) (x:Site):
    ENNReal.ofReal (actualRelativeMarginal n f h x)^2=actualFiberPairSq n f x:=by
  rw [←ENNReal.ofReal_pow (by unfold actualRelativeMarginal;positivity) 2]
  exact actualPairVec_energy n f x (h x)

theorem actualMarginalSquareMass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1)
    (h:∀ x,actualFiberPairSq n f x≠⊤):
    scalarSquareMass (actualRelativeMarginal n f h)=((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f:=by
  unfold scalarSquareMass
  simp_rw [actualMarginalSq]
  exact actualFiberPairMass n hn χ f hf hc

theorem actualFiberFilledMarginalLogBound (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1)
    (hM:actualFiberMass n f≠⊤) (hEnergy:actualFiberEnergy n f≠⊤)
    (lam:ℝ) (hlam:0<lam) (v:Site) (hv:v≠(0,0)):
    actualFiberPairSq n f v≤ENNReal.ofReal (greenLogFactor lam)*
      (ENNReal.ofReal lam*2*((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f+
      1026*((n-1:ℕ):ℝ≥0∞)*actualFiberEnergy n f):=by
  let h:=actualMarginalFinite n hn χ f hf hc hM
  let r:=actualRelativeMarginal n f h
  let s:=actualOriginFilled r
  have hr:∀ x,0≤r x:=fun _=>norm_nonneg _
  have hm:scalarSquareMass r=((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f:=
    actualMarginalSquareMass n hn χ f hf hc h
  have hmf:scalarSquareMass r≠⊤:=by rw [hm];exact ENNReal.mul_ne_top (by finiteness) hM
  have he:actualFiberPuncturedEnergy r≤((n-1:ℕ):ℝ≥0∞)*actualFiberEnergy n f:=
    actualFiberMarginalPuncturedEnergy n χ f hf hc h
  have hef:actualFiberPuncturedEnergy r≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hEnergy) he
  have hsm:scalarSquareMass s≤2*scalarSquareMass r:=actualOriginFilledMass r hr hmf
  have hsmf:scalarSquareMass s≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hmf) hsm
  have hsE:scalarDirectedEnergy s≤513*actualFiberPuncturedEnergy r:=actualOriginFilledEnergy r hef
  have hs:∀ x,0≤s x:=by
    intro x;unfold s actualOriginFilled
    split_ifs
    · exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hr _) (hr _)) (hr _)) (hr _)) (by norm_num)
    · exact hr _
  have hh:=actualScalarWeightedLogTrace lam hlam s hs hsmf v
  have hvv:s v=r v:=by simp [s,actualOriginFilled,hv]
  rw [hvv,actualMarginalSq] at hh
  apply hh.trans
  apply mul_le_mul_left'
  rw [hm] at hsm
  calc
    _ ≤ ENNReal.ofReal lam*(2*(((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f))+
      2*(513*(((n-1:ℕ):ℝ≥0∞)*actualFiberEnergy n f)) :=
      add_le_add (mul_le_mul_left' hsm _) (mul_le_mul_left' (hsE.trans (mul_le_mul_left' he _)) _)
    _ = _ :=by ring

#print axioms actualFiberFilledMarginalLogBound
end
end ASEPTwoPin
