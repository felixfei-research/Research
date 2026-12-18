import NashSiteReference
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def siteWrong {n : ℕ} (est : (LocalEdge n→ℝ)→Spin (Fin n))
    (x : Spin (Fin n)) (j : Fin n) : Set (LocalEdge n→ℝ) :=
  {y | corrSpin (est y) x j ≠ x j}

lemma siteWrong_measurable {n : ℕ} {est : (LocalEdge n→ℝ)→Spin (Fin n)}
    (he : Measurable est) (x : Spin (Fin n)) (j : Fin n) :
    MeasurableSet (siteWrong est x j) := by
  exact he (MeasurableSet.of_discrete :
    MeasurableSet {a : Spin (Fin n) | corrSpin a x j ≠ x j})

def siteBudget (k : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, (ENNReal.ofReal (badProb i)+ENNReal.ofReal (badProb (i+1)))

private lemma merge_margin {b l B s : ℝ}
    (hb : 0<b) (hl : 0<l) (hB0 : 0≤B) (hB : B≤b/64)
    (hs : 15/16≤s) (hs' : s≤1) : 0 < b*l*s-B*l*(s+1) := by
  have U : B*l*(s+1) ≤ B*l*2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB0 hl.le)
  have V : B*l*2 ≤ (b/64)*l*2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hl.le) (by norm_num)
  have W : b*l*(15/16)≤b*l*s :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg hb.le hl.le)
  linarith [mul_pos hb hl]

set_option maxHeartbeats 1500000 in
theorem actual_site_error {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (h : ∀ k, neededTailLog k ≤ β^2*edgeScale α k) (k : ℕ) :
    ∀ (x : Spin (Fin (length k))) (j : Fin (length k)),
      gaussianVector (blockMean α β x) (siteWrong (blockEstimator α k) x j) ≤ siteBudget k := by
  induction k with
  | zero =>
    intro x j
    have H : siteWrong (blockEstimator α 0) x j = ∅ := by
      ext y
      have hj : j=(0:Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      subst j
      change (corrSpin (blockEstimator α 0 y) x (0:Fin 1) ≠ x (0:Fin 1)) ↔ False
      change (orientedBool true (decide (0≤∑ v : Fin 1, sign true*sign true*sign (x v))) ≠ x (0:Fin 1)) ↔ False
      rw [Fin.sum_univ_one]
      cases x (0:Fin 1) <;> norm_num [sign,orientedBool]
    rw [H,measure_empty]; exact zero_le _
  | succ k IS =>
    intro x j
    have IH := actual_block_failure hα hβ h k
    have ht := h k
    let b := branching k
    let l := length k
    let s := sigma k
    let est := blockEstimator α k
    let u : Fin b → Spin (Fin l) := fun i j => x (finProdFinEquiv (i,j))
    let m : SplitEdge b l → ℝ := blockMean α β x ∘ (splitActualEdges b l).symm
    let F := fun y : LocalEdge (b*l) → ℝ => splitSample (fun e => y ((splitActualEdges b l).symm e))
    let A := (Prod.fst ⁻¹' badBlock s est u (badCap k)) ∪ anyBadCross α s crossDistance est u
    have hm : MeasurePreserving F (gaussianVector (blockMean α β x)) ((pastLaw m).prod (freshLaw m)) :=
      flattenSample_actual _
    have he : Measurable est := blockEstimator_measurable α k
    have hA : MeasurableSet A := (badBlock_measurable s est he u _).preimage measurable_fst |>.union
      (MeasurableSet.iUnion fun j => (badCrossSet_measurable α s crossDistance est he u j).preimage
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
    have bound := actual_round_bound (b:=b) (l:=l) (branching_pos k) (length_pos k) hα hβ
      (sigma_bounds k).1 crossDistance crossDistance_bounds est he u m (block_mean_cross α β x)
      (ENNReal.ofReal (badProb k)) (fun i => blockFail s est (u i))
      (fun i => by ext y; simp [s,blockFail,overlap,corrOverlap,sign])
      (fun i => by
        have Q := IH (u i)
        have E : (fun e => m (.inl (i,e))) = blockMean α β (u i) := funext (block_mean_in α β x i)
        rw [E]
        exact Q) (badCap k)
    have hfail : ((pastLaw m).prod (freshLaw m)) A ≤ ENNReal.ofReal (badProb (k+1)) := by
      apply bound.trans
      have K : ((b:ℝ≥0∞) * ENNReal.ofReal (badProb k))^(badCap k) ≤ ENNReal.ofReal (badProb (k+1)/2) := by
        have X := ENNReal.ofReal_le_ofReal (bad_child_budget k)
        have hP : (0:ℝ)≤(branching k : ℝ)*badProb k := by unfold badProb; positivity
        rw [ENNReal.ofReal_pow hP, ENNReal.ofReal_mul (Nat.cast_nonneg _)] at X
        simpa [b,badCap] using X
      have L : (b:ℝ≥0∞)^2 * ENNReal.ofReal (Real.exp (-(β^2*((l:ℝ)^(2-α)/(b:ℝ)^α)))) ≤
          ENNReal.ofReal (badProb (k+1)/2) := by
        have X := ENNReal.ofReal_le_ofReal (cross_union_budget k _ ht)
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (Nat.cast_nonneg _)] at X
        simpa [b,l,edgeScale] using X
      refine (add_le_add K L).trans ?_
      rw [← ENNReal.ofReal_add (by unfold badProb; positivity) (by unfold badProb; positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  
    let ij := finProdFinEquiv.symm j
    let i := ij.1
    let t := ij.2
    have jEq : finProdFinEquiv (i,t)=j := finProdFinEquiv.apply_symm_apply j
    let D := blockFail s est (u i) ∪ siteWrong est (u i) t
    have hD : MeasurableSet D :=
      (blockFail_measurable s he _).union (siteWrong_measurable he _ _)
    have hchild := measurePreserving_eval (fun k : Fin b => gaussianVector (fun e=>m (.inl (k,e)))) i
    have hmch : (fun e=>m (.inl (i,e))) = blockMean α β (u i) := funext (block_mean_in α β x i)
    have hproj : MeasurePreserving (fun p : Past b l × Fresh b l => p.1 i)
        ((pastLaw m).prod (freshLaw m)) (gaussianVector (blockMean α β (u i))) := by
      rw [← hmch]
      exact hchild.comp (measurePreserving_fst (μ:=pastLaw m) (ν:=freshLaw m))
    have hsub : siteWrong (blockEstimator α (k+1)) x j ⊆
        F ⁻¹' (A ∪ (fun p : Past b l × Fresh b l=>p.1 i) ⁻¹' D) := by
      intro y hy
      by_contra hn
      let p := F y
      have nA : p ∉ A := fun hA => hn (Or.inl hA)
      have nD : p.1 i ∉ D := fun hD => hn (Or.inr hD)
      have N₁ : p.1 ∉ badBlock s est u (badCap k) := fun h=>nA (Or.inl h)
      have N₂ (j : LocalEdge b) : (p.1,p.2 j) ∉ badCrossSet α s crossDistance est u j :=
        fun h => nA (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
      let B := NishimoriMerge.size (fun i => !goodChild s est u p.1 i)
      have hBN : B < (badCap k:ℕ) := by
        dsimp only [B]
        rw [badCount_eq]
        exact_mod_cast lt_of_not_ge N₁
      have hB : (B:ℝ) ≤ eta k*(b:ℝ) := by rw [← badCap_eq]; exact_mod_cast hBN.le
      have hb : (0:ℝ)<b := by exact_mod_cast branching_pos k
      have hl : (0:ℝ)<l := by exact_mod_cast length_pos k
      have hB' : (B:ℝ) ≤ (b:ℝ)/64 := by
        linarith [mul_le_mul_of_nonneg_right (eta_bounds k).2 hb.le]
      have hbig : 3*B < (b:ℤ) := by exact_mod_cast (show (3:ℝ)*(B:ℝ) < (b:ℝ) by linarith)
      have hBZ : 0≤B := by
        dsimp only [B]
        rw [badCount_eq]
        exact Int.natCast_nonneg _
      have hB0 : (0:ℝ)≤(B:ℝ) := Int.cast_nonneg.mpr hBZ
      have hpos : 0 < (b:ℝ)*l*s-(B:ℝ)*l*(s+1) :=
        merge_margin hb hl hB0 hB' (sigma_bounds k).1 (sigma_bounds k).2
      have hi : goodChild s est u p.1 i=true := by
        have nF : p.1 i ∉ blockFail s est (u i) := fun h=>nD (Or.inl h)
        unfold goodChild
        apply decide_eq_true
        change ¬|overlap (est (p.1 i)) (u i)| < (l:ℝ)*s at nF
        have eq : corrOverlap (est (p.1 i)) (u i) true = overlap (est (p.1 i)) (u i) := by
          simp [corrOverlap,overlap,sign]
        rw [eq]
        exact le_of_not_gt nF
      have H := good_child_reference_matches α s crossDistance est u p hbig N₂ hpos i hi t
      have HY : sampleJoin p = (fun e => y ((splitActualEdges b l).symm e)) := by
        funext e
        rcases e with ⟨i,e⟩|⟨i,e⟩ <;> rfl
      rw [HY,jEq] at H
      have HX : (fun k : Fin b × Fin l=>u k.1 k.2) ∘ finProdFinEquiv.symm = x := by
        funext j
        exact congrArg x (finProdFinEquiv.apply_symm_apply j)
      rw [HX] at H
      have ng : corrSpin (est (p.1 i)) (u i) t = u i t :=
        not_ne_iff.mp (fun h => nD (Or.inr h))
      rw [ng] at H
      exact hy (H.trans (congrArg x jEq))
    refine (measure_mono hsub).trans ?_
    have E := Measure.map_apply (μ:=gaussianVector (blockMean α β x)) hm.measurable
      (hA.union (hD.preimage hproj.measurable))
    rw [hm.map_eq] at E
    rw [← E]
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply hproj.measurable hD, hproj.map_eq]
    have hc := (measure_union_le _ _).trans (add_le_add (IH (u i)) (IS (u i) t))
    rw [siteBudget,Finset.sum_range_succ]
    change _ ≤ siteBudget k + _
    exact (add_le_add hfail hc).trans_eq (by simp only [add_comm, add_left_comm, add_assoc])
  

#print axioms actual_site_error
end NishimoriCoexistence
