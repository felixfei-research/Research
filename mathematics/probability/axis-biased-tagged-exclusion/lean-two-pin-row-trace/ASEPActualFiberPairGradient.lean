import ASEPActualFiberPairMarginal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualFiberPairMask_swap (n:ℕ) (f:Finset Site→ℂ) (v w:Site)
    (hv:v≠(0,0)) (hw:w≠(0,0)) (B:Finset Site):
    actualFiberPairMask n f w (swapSet v w B)=
      if B.card=n∧(0,0)∈B∧v∈B then f (swapSet v w B) else 0 :=by
  classical
  unfold actualFiberPairMask
  rw [swapSet_card]
  have hz:(0,0)∈swapSet v w B↔(0,0)∈B:=by rw [swapSet_mem,Equiv.swap_apply_of_ne_of_ne hv.symm hw.symm]
  have ha:w∈swapSet v w B↔v∈B:=by simp [swapSet_mem]
  simp [hz,ha,hw]

theorem actualFiberPairDiff_pointwise (n:ℕ) (f:Finset Site→ℂ) (v w:Site)
    (hv:v≠(0,0)) (hw:w≠(0,0)) (hvw:neighbor v w) (B:Finset Site):
    ENNReal.ofReal (‖actualFiberPairMask n f v B-actualFiberPairMask n f w (swapSet v w B)‖^2)=
      actualPairActiveTerm n f ((v,w),B):=by
  classical
  rw [actualFiberPairMask_swap n f v w hv hw]
  unfold actualFiberPairMask actualPairActiveTerm
  by_cases hc:B.card=n∧(0,0)∈B∧v∈B
  · by_cases hb:w∈B
    · have he:swapSet v w B=B:=swapSet_fixed_of_both v w B (iff_of_true hc.2.2 hb)
      simp [hv,hw,hvw,hc.1,hc.2.1,hc.2.2,hb,he]
    · simp [hv,hw,hvw,hc.1,hc.2.1,hc.2.2,hb,fullMarkedMass,markedNorm]
  · have hh:¬(B.card=n∧(0,0)∈B∧v∈B∧w∉B):=fun h=>hc ⟨h.1,h.2.1,h.2.2.1⟩
    have hh':¬(v≠(0,0)∧B.card=n∧(0,0)∈B∧v∈B):=fun h=>hc h.2
    have hh'':¬(neighbor v w∧B.card=n∧(0,0)∈B∧v∈B∧w∉B∧v≠(0,0)∧w≠(0,0)):=fun h=>hc ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
    rw [if_neg hh',if_neg hc,if_neg hh'']
    simp

theorem actualFiberPairMarginal_edge (n:ℕ) (f:Finset Site→ℂ) (v w:Site)
    (hv:v≠(0,0)) (hw:w≠(0,0)) (hvw:neighbor v w)
    (hE:∀ x,actualFiberPairSq n f x≠⊤):
    ENNReal.ofReal ((‖actualFiberPairVec n f v (hE v)‖-‖actualFiberPairVec n f w (hE w)‖)^2)≤
      ∑' B,actualPairActiveTerm n f ((v,w),B):=by
  let u:=actualFiberPairVec n f v (hE v)
  let t:=reindexPairLp v w (actualFiberPairVec n f w (hE w))
  have h:=abs_norm_sub_norm_le u t
  rw [reindexPairLp_norm] at h
  have hh: (‖u‖-‖actualFiberPairVec n f w (hE w)‖)^2≤‖u-t‖^2:=by
    rw [←sq_abs (‖u‖-‖actualFiberPairVec n f w (hE w)‖)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  apply (ENNReal.ofReal_le_ofReal hh).trans
  have hnorm:‖u-t‖^2=∑' B:Finset Site,‖(u-t) B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (u-t)
  have hs:Summable fun B:Finset Site=>‖(u-t) B‖^2:=by
    simpa using (lp.memℓp (u-t)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  rw [hnorm,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  apply ENNReal.tsum_le_tsum
  intro B
  change ENNReal.ofReal (‖actualFiberPairMask n f v B-actualFiberPairMask n f w (swapSet v w B)‖^2)≤_
  rw [actualFiberPairDiff_pointwise n f v w hv hw hvw B]

def actualFiberPuncturedEnergy (r:Site→ℝ):ℝ≥0∞:=by
  classical exact ∑' p:Site×Site,if neighbor p.1 p.2∧p.1≠(0,0)∧p.2≠(0,0) then ENNReal.ofReal ((r p.1-r p.2)^2) else 0

theorem actualFiberMarginalPuncturedEnergy (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1)
    (hE:∀ x,actualFiberPairSq n f x≠⊤):
    actualFiberPuncturedEnergy (fun x=>‖actualFiberPairVec n f x (hE x)‖)≤
      ((n-1:ℕ):ℝ≥0∞)*actualFiberEnergy n f:=by
  classical
  apply le_trans _ (actualPairSpectatorEnergy n χ f hf hc)
  unfold actualFiberPuncturedEnergy
  rw [ENNReal.tsum_prod (f:=fun (p:Site×Site) (B:Finset Site)=>actualPairActiveTerm n f (p,B))]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases h:neighbor p.1 p.2∧p.1≠(0,0)∧p.2≠(0,0)
  · rw [if_pos h]
    exact actualFiberPairMarginal_edge n f p.1 p.2 h.2.1 h.2.2 h.1 hE
  · rw [if_neg h]
    exact zero_le _

#print axioms actualFiberMarginalPuncturedEnergy
end
end ASEPTwoPin
