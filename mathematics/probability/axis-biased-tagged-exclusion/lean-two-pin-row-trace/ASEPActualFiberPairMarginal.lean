import ASEPActualFiberPairSpectatorEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualFiberPairMask (n:ℕ) (f:Finset Site→ℂ) (v:Site) (B:Finset Site):ℂ:=by
  classical exact if v≠(0,0)∧B.card=n∧(0,0)∈B∧v∈B then f B else 0

theorem actualFiberPairMask_energy (n:ℕ) (f:Finset Site→ℂ) (v:Site) (B:Finset Site):
    ENNReal.ofReal (‖actualFiberPairMask n f v B‖^2)=actualFiberPairTerm n f v B:=by
  classical
  unfold actualFiberPairMask actualFiberPairTerm
  split_ifs <;> simp

abbrev FiberPairLp:=lp (fun _:Finset Site=>ℂ) 2

def actualFiberPairVec (n:ℕ) (f:Finset Site→ℂ) (v:Site)
    (hE:actualFiberPairSq n f v≠⊤):FiberPairLp:=
  ⟨actualFiberPairMask n f v,memℓp_gen (by
    have h:=ENNReal.summable_toReal (by change (∑' B,ENNReal.ofReal (‖actualFiberPairMask n f v B‖^2))≠⊤;simp_rw [actualFiberPairMask_energy];exact hE)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    convert h using 1
    funext B
    norm_num [Real.rpow_natCast])⟩

theorem actualPairVec_energy (n:ℕ) (f:Finset Site→ℂ) (v:Site) (hE:actualFiberPairSq n f v≠⊤):
    ENNReal.ofReal (‖actualFiberPairVec n f v hE‖^2)=actualFiberPairSq n f v:=by
  let u:=actualFiberPairVec n f v hE
  have hnorm:‖u‖^2=∑' B:Finset Site,‖u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) u
  have hs:Summable fun B:Finset Site=>‖u B‖^2:=by
    have h:=lp.memℓp u
    simpa using h.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  change ENNReal.ofReal (‖u‖^2)=_
  rw [hnorm,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  unfold actualFiberPairSq
  exact tsum_congr (fun B=>actualFiberPairMask_energy n f v B)

def swapCloudEquiv (v w:Site):Finset Site≃Finset Site:=
  ⟨swapSet v w,swapSet v w,swapSet_inv v w,swapSet_inv v w⟩

def reindexPairLp (v w:Site) (u:FiberPairLp):FiberPairLp:=
  ⟨fun B=>u (swapSet v w B),memℓp_gen (by
    have h:Summable fun B:Finset Site=>‖u B‖^(2:ℝ≥0∞).toReal:=
      (lp.memℓp u).summable (by norm_num)
    exact h.comp_injective (swapCloudEquiv v w).injective)⟩

theorem reindexPairLp_norm (v w:Site) (u:FiberPairLp):
    ‖reindexPairLp v w u‖=‖u‖:=by
  have h1:‖reindexPairLp v w u‖^2=∑' B,‖u (swapSet v w B)‖^2:=by
    simpa [reindexPairLp] using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (reindexPairLp v w u)
  have h2:‖u‖^2=∑' B,‖u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) u
  have h3:= (swapCloudEquiv v w).tsum_eq (fun B=>‖u B‖^2)
  change (∑' B,‖u (swapSet v w B)‖^2)=∑' B,‖u B‖^2 at h3
  rw [h3,←h2] at h1
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.ge)

#print axioms actualPairVec_energy
#print axioms reindexPairLp_norm
end
end ASEPTwoPin
