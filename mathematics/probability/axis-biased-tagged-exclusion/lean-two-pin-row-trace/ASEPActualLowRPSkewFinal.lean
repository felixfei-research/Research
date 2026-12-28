import ASEPActualLowTranslationFullSkew
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

theorem finiteTranslationDomain_zero (g:Finset Site→ℂ) (S:Finset (Finset Site)) (hg:∀ B∉S,g B=0)
    (B:Finset Site) (hb:B∉finiteTranslationSkewDomain S):
    g B=0 ∧ g (tyCloud B)=0 ∧ g (successorCloud (tyCloud B))=0:=by
  have hB:B∉S:=fun h=>hb (Finset.mem_union_left _ h)
  have hT:tyCloud B∉finiteSkewDomain S:=fun h=>hb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tyCloud B,h,tyInvCloud_tyCloud B⟩))
  have hn:tyCloud B∉S:=fun h=>hT (Finset.mem_union_left _ h)
  have hs:successorCloud (tyCloud B)∉S:=fun h=>hT (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨successorCloud (tyCloud B),h,predecessor_successor_cloud _⟩))
  exact ⟨hg _ hB,hg _ hn,hg _ hs⟩

theorem actualRPSkewFiniteLegDomain (f g:Finset Site→ℂ) (S U:Finset (Finset Site))
    (hg:∀ B∉S,g B=0) (h:finiteTranslationSkewDomain S⊆U):
    rForm f g U=rForm f g (finiteTranslationSkewDomain S):=by
  unfold rForm shiftedPForm
  rw [←Finset.sum_subset h (f:=fun B=>star (g B)*(f (successorCloud (tyCloud B))-f (tyCloud B))),
    ←Finset.sum_subset h (f:=fun B=>star (f B)*(g (successorCloud (tyCloud B))-g (tyCloud B)))]
  · intro B _ hB
    have hz:=finiteTranslationDomain_zero g S hg B hB
    simp [hz.2.1,hz.2.2]
  · intro B _ hB
    simp [(finiteTranslationDomain_zero g S hg B hB).1]

theorem rForm_skew_norm (f g:Finset Site→ℂ) (S:Finset (Finset Site)):
    ‖rForm g f S‖=‖rForm f g S‖:=by
  have h:rForm g f S= -star (rForm f g S):=by unfold rForm;rw [star_sub,star_star];ring
  rw [h,norm_neg,norm_star]

theorem actualLowRPSkewCubic (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (S:Finset (Finset Site))
    (hc:∀ B∈S,B.card=n) (hg:∀ B∉S,g B=0):
    ENNReal.ofReal (‖rForm (actualCloudMomentumProjection n hn δ f hf) g (finiteTranslationSkewDomain S)‖^2)≤
       (24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*
          complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  apply (actualLowRPSkewFiniteLeg n hn δ hd0 hd f g hf S hc hg).trans
  have hn1:(1:ℝ≥0∞)≤(n:ℝ≥0∞):=by exact_mod_cast hn
  have hn2:(1:ℝ≥0∞)≤(n:ℝ≥0∞)^2:=by
    simpa only [pow_two,one_mul] using mul_le_mul' hn1 hn1
  have hC:(4608:ℝ≥0∞)^2≤(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2:=by
    simpa only [mul_one] using mul_le_mul_left' hn2 ((4608:ℝ≥0∞)^2)
  apply mul_le_mul' _ le_rfl;apply mul_le_mul' _ le_rfl
  calc
    _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2)+2*(n:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞):=
      mul_le_mul' (mul_le_mul' (mul_le_mul_left' (add_le_add (mul_le_mul_left' (add_le_add le_rfl hC) _) le_rfl) _) le_rfl) le_rfl
    _ = _ :=by ring

#print axioms actualRPSkewFiniteLegDomain
#print axioms actualLowRPSkewCubic
end
end ASEPTwoPin
