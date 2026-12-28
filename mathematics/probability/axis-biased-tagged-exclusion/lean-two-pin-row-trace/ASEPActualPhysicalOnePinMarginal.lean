import ASEPActualTrueFreeWeightedBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualOnePinMask (n:ℕ) (g:Finset Site→ℂ) (x:Site) (B:Finset Site):ℂ:=by
  classical exact if B.card=n∧x∈B then g B else 0

def actualOnePinVec (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (x:Site):FiberPairLp:=
  ⟨actualOnePinMask n g x,memℓp_gen (by
    have h:Summable fun B:Finset Site=>‖actualOnePinMask n g x B‖^2:=by
      apply hg.of_nonneg_of_le (fun _=>sq_nonneg _)
      intro B;unfold actualOnePinMask;split_ifs <;> simp
    simpa using h)⟩

theorem actualOnePinNorm (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (x:Site):
    ENNReal.ofReal (‖actualOnePinVec n g hg x‖^2)=
      ∑' B:Finset Site,if B.card=n∧x∈B then ENNReal.ofReal (‖g B‖^2) else 0:=by
  classical
  let u:=actualOnePinVec n g hg x
  have hnorm:‖u‖^2=∑' B:Finset Site,‖u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) u
  have hs:Summable fun B:Finset Site=>‖u B‖^2:=by
    simpa using (lp.memℓp u).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  change ENNReal.ofReal (‖u‖^2)=_
  rw [hnorm,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  apply tsum_congr;intro B
  change ENNReal.ofReal (‖actualOnePinMask n g x B‖^2)=_
  unfold actualOnePinMask;split_ifs <;> simp

theorem actualOnePinMarginalMass (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    scalarSquareMass (fun x=>‖actualOnePinVec n g hg x‖)=(n:ℝ≥0∞)*homogeneousSqMass n g:=by
  classical
  unfold scalarSquareMass
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _) 2,actualOnePinNorm n g hg]
  rw [←ENNReal.tsum_prod (f:=fun (x:Site) (B:Finset Site)=>if B.card=n∧x∈B then ENNReal.ofReal (‖g B‖^2) else 0)]
  rw [←(Equiv.prodComm Site (Finset Site)).symm.tsum_eq (fun p:Site×Finset Site=>if p.2.card=n∧p.1∈p.2 then ENNReal.ofReal (‖g p.2‖^2) else 0)]
  change (∑' p:Finset Site×Site,if p.1.card=n∧p.2∈p.1 then ENNReal.ofReal (‖g p.1‖^2) else 0)=_
  rw [ENNReal.tsum_prod (f:=fun (B:Finset Site) (x:Site)=>if B.card=n∧x∈B then ENNReal.ofReal (‖g B‖^2) else 0)]
  unfold homogeneousSqMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro B
  by_cases hc:B.card=n
  · simp_rw [hc,true_and,if_true]
    rw [tsum_eq_sum (s:=B) (fun x hx=>by simp [hx])]
    rw [Finset.sum_congr rfl (fun x hx=>if_pos hx),Finset.sum_const,nsmul_eq_mul,hc]
  · simp [hc]

theorem actualOnePinMask_swap (n:ℕ) (g:Finset Site→ℂ) (x y:Site) (B:Finset Site):
    actualOnePinMask n g y (swapSet x y B)=if B.card=n∧x∈B then g (swapSet x y B) else 0:=by
  classical
  unfold actualOnePinMask
  rw [swapSet_card]
  simp [swapSet_mem]

theorem actualOnePinMarginal_edge (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (x y:Site) (hxy:neighbor x y):
    ENNReal.ofReal ((‖actualOnePinVec n g hg x‖-‖actualOnePinVec n g hg y‖)^2)≤
      ∑' B:Finset Site,fullMarkedMass n g ((x,y),B):=by
  classical
  let u:=actualOnePinVec n g hg x
  let t:=reindexPairLp x y (actualOnePinVec n g hg y)
  have h:=abs_norm_sub_norm_le u t
  rw [reindexPairLp_norm] at h
  have hh:(‖u‖-‖actualOnePinVec n g hg y‖)^2≤‖u-t‖^2:=by
    rw [←sq_abs (‖u‖-‖actualOnePinVec n g hg y‖)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  apply (ENNReal.ofReal_le_ofReal hh).trans
  have hnorm:‖u-t‖^2=∑' B:Finset Site,‖(u-t) B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (u-t)
  have hs:Summable fun B:Finset Site=>‖(u-t) B‖^2:=by
    simpa using (lp.memℓp (u-t)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  rw [hnorm,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  apply ENNReal.tsum_le_tsum;intro B
  change ENNReal.ofReal (‖actualOnePinMask n g x B-actualOnePinMask n g y (swapSet x y B)‖^2)≤_
  rw [actualOnePinMask_swap]
  unfold actualOnePinMask fullMarkedMass markedNorm
  by_cases hc:B.card=n∧x∈B
  · simp [hc,hxy]
  · rw [if_neg hc,if_neg hc]
    simp

theorem actualOnePinMarginalEnergy (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    scalarDirectedEnergy (fun x=>‖actualOnePinVec n g hg x‖)≤complexExchangeEnergy n g:=by
  classical
  unfold scalarDirectedEnergy scalarDirectedEnergyTerm
  change _≤∑' e:MarkedEdge,fullMarkedMass n g e
  rw [ENNReal.tsum_prod (f:=fun e B=>fullMarkedMass n g (e,B))]
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases he:neighbor e.1 e.2
  · rw [if_pos he];exact actualOnePinMarginal_edge n g hg _ _ he
  · rw [if_neg he];exact zero_le _

#print axioms actualOnePinMarginalMass
#print axioms actualOnePinMarginalEnergy
end
end ASEPTwoPin
