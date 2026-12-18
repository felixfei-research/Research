import NashInduct
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def orientedBool (s b : Bool) : Bool := if b then s else !s

def corrSpin {l : ℕ} (a x : Spin (Fin l)) : Spin (Fin l) :=
  fun j=>orientedBool (a j) (truthFlip a x)

lemma corrOverlap_choose_of_pos {l : ℕ} (a x : Spin (Fin l)) (v : Bool)
    (hv : 0<corrOverlap a x v) : truthFlip a x=v := by
  have E : corrOverlap a x false = -corrOverlap a x true := by
    unfold corrOverlap
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> cases x i <;> norm_num [sign]
  cases v
  · rw [E] at hv
    simp [truthFlip,show ¬0≤corrOverlap a x true by linarith]
  · simp [truthFlip,hv.le]

lemma good_child_reference_matches {b l : ℕ} (α σ : ℝ)
    (r : LocalEdge b → Fin l × Fin l → ℝ)
    (est : (LocalEdge l → ℝ) → Spin (Fin l)) (x : Fin b → Spin (Fin l))
    (p : Past b l × Fresh b l)
    (hb : 3*NishimoriMerge.size (fun i => !goodChild σ est x p.1 i) < b)
    (hc : ∀ j : LocalEdge b, (p.1,p.2 j) ∉ badCrossSet α σ r est x j)
    (hp : 0 < (b:ℝ)*l*σ - (↑(NishimoriMerge.size (fun i => !goodChild σ est x p.1 i)):ℝ)*l*(σ+1))
    (i : Fin b) (hi : goodChild σ est x p.1 i=true) (j : Fin l) :
    corrSpin (estimateChildren α r est (sampleJoin p) ∘ finProdFinEquiv.symm)
      ((fun k : Fin b × Fin l => x k.1 k.2) ∘ finProdFinEquiv.symm) (finProdFinEquiv (i,j))
      = corrSpin (est (p.1 i)) (x i) j := by
  let a (i : Fin b) := est (p.1 i)
  let v (e : LocalEdge b) := decide (0 ≤ ∑ q, crossCoeff α (r e) (a e.val.1) (a e.val.2) true true q*p.2 e q)
  let g := goodChild σ est x p.1
  let truth (i : Fin b) := truthFlip (a i) (x i)
  have G : ∀ i, g i = true → (l:ℝ)*σ ≤ corrOverlap (a i) (x i) (truth i) := by
    intro i hi
    rw [truthFlip_spec]
    exact of_decide_eq_true hi
  have V : ∀ e : LocalEdge b, g e.val.1 = true → g e.val.2 = true →
      (!(v e)) = (truth e.val.1 ^^ truth e.val.2) := by
    intro e h₁ h₂
    have N := hc e
    change ¬ (_ ∧ _ ∧ _) at N
    have H : 0 < ∑ q, crossCoeff α (r e) (a e.val.1) (a e.val.2) (truth e.val.1) (truth e.val.2) q*p.2 e q :=
      lt_of_not_ge fun w => N ⟨G _ h₁,G _ h₂,w⟩
    rw [corrected_cross_score] at H
    exact cross_vote_correct _ _ _ H
  obtain ⟨s,hs⟩ := bestOrientation_agrees v g truth V (merge_count_priority g hb)
  let P := estimateChildren α r est (sampleJoin p) ∘ finProdFinEquiv.symm
  let X := (fun k : Fin b × Fin l => x k.1 k.2) ∘ finProdFinEquiv.symm
  have point (k : Fin b × Fin l) : P (finProdFinEquiv k)=orientedBool (a k.1 k.2) (bestOrientation v k.1) := by
    simp only [P,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  have HB (k : Fin b) :
      (l:ℝ)*σ - (↑(NishimoriMerge.bit (!g k)):ℝ)*l*(σ+1) ≤
        -sign s * corrOverlap (a k) (x k) (bestOrientation v k) := by
    by_cases hk : g k = true
    · simp only [hk,Bool.not_true,NishimoriMerge.bit,Bool.false_eq_true,if_false,Int.cast_zero,zero_mul,sub_zero,hs k hk]
      rw [neg_mul,corrOverlap_xor,neg_neg]
      exact G k hk
    · have hf : g k=false := Bool.eq_false_iff.mpr hk
      simp only [hf,Bool.not_false,NishimoriMerge.bit,if_true,Int.cast_one,one_mul]
      have hB := abs_le.mp (corrOverlap_abs_le (a k) (x k) (bestOrientation v k))
      cases s <;> simp [sign] <;> linarith [show (l:ℝ)*σ-l*(σ+1) = -l by ring]
  have Hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>HB k)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Hsum
  have correction :
      corrOverlap P X (!s) = -sign s * ∑ k, corrOverlap (a k) (x k) (bestOrientation v k) := by
    unfold corrOverlap
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [point]
    simp only [X, Function.comp_apply, Equiv.symm_apply_apply]
    change sign (!s)*sign (orientedBool (a k t) (bestOrientation v k))*sign (x k t)=
      -sign s*(sign (bestOrientation v k)*sign (a k t)*sign (x k t))
    cases s <;> cases (bestOrientation v k) <;> cases (a k t) <;> cases (x k t) <;> norm_num [orientedBool,sign,X]
  have hpM : 0 < corrOverlap P X (!s) := by
    rw [correction]
    unfold NishimoriMerge.size at hp
    push_cast at hp
    have Hrel : (↑b * (↑l * σ) - (∑ k, (NishimoriMerge.bit (!g k):ℝ)) * (↑l * (σ+1))) ≤
        -sign s * ∑ k, corrOverlap (a k) (x k) (bestOrientation v k) := by
      convert Hsum using 1 <;> ring
    dsimp only [g] at Hsum
    exact hp.trans_le Hsum
  have Hchoice := corrOverlap_choose_of_pos P X (!s) hpM
  change corrSpin P X (finProdFinEquiv (i,j)) = _
  unfold corrSpin
  rw [Hchoice,point,hs i hi]
  change orientedBool (orientedBool (a i j) (truth i ^^ s)) (!s) = orientedBool (a i j) (truth i)
  cases s <;> cases (truth i) <;> cases (a i j) <;> rfl

#print axioms good_child_reference_matches
end NishimoriCoexistence
