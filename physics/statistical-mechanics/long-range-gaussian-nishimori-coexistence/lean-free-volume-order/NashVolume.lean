import NashPartial
import NashTransfer

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal Topology

theorem gaussianVector_restrict {I J : Type*} [Fintype I] [Fintype J] (f : I ↪ J)
    (m : J → ℝ) :
    MeasurePreserving (fun y : J → ℝ => y ∘ f) (gaussianVector m) (gaussianVector (m ∘ f)) := by
  let X (i : I) (y : J → ℝ) := y (f i)
  have hX (i : I) : Measurable (X i) := measurable_pi_apply _
  let M (j : J) := gaussianReal (m j) 1
  have I₀ : iIndepFun (fun j (y : J → ℝ) => y j) (gaussianVector m) :=
    iIndepFun_pi (μ:=M) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have I₁ : iIndepFun X (gaussianVector m) := I₀.precomp f.injective
  refine ⟨measurable_pi_lambda _ hX,?_⟩
  have H := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).mp I₁
  change (gaussianVector m).map (fun y i => X i y) = _
  rw [H]
  change Measure.pi (fun i => (gaussianVector m).map (X i)) = Measure.pi _
  congr 1
  funext i
  exact (measurePreserving_eval M (f i)).map_eq

def prefixEdge {v n : ℕ} (h : v≤n) : LocalEdge v ↪ LocalEdge n where
  toFun e := ⟨(Fin.castLE h e.val.1,Fin.castLE h e.val.2),e.property⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    have H := congrArg Subtype.val hab
    exact Prod.ext (Fin.castLE_injective h (congrArg Prod.fst H)) (Fin.castLE_injective h (congrArg Prod.snd H))

theorem prefix_observation {v n : ℕ} (h : v≤n) (α β : ℝ) (x : Spin (Fin n)) :
    MeasurePreserving (fun y => y ∘ prefixEdge h) (gaussianVector (blockMean α β x))
      (gaussianVector (blockMean α β (x ∘ Fin.castLE h))) :=
  gaussianVector_restrict (prefixEdge h) (blockMean α β x)

theorem branching_gt_one (k : ℕ) : 1<branching k := by
  unfold branching
  have h : 2≤(2:ℕ)^(k+12) := by
    calc
      2 = (2:ℕ)^1 := by decide
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have H : 1≤(k+1)^2 := by
    calc 1 = (1:ℕ)^2 := by decide
         _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have J := Nat.mul_le_mul h H
  omega

theorem length_strict : StrictMono length := strictMono_nat_of_lt_succ fun k => by
  rw [length]
  nlinarith [branching_gt_one k,length_pos k]

theorem scale_exists {n : ℕ} (hn : 0<n) :
    ∃ k : ℕ, length k≤n ∧ n<length (k+1) := by
  have D : ∃ k, n < length k := ⟨n+1,(Nat.lt_succ_self n).trans_le (length_strict.le_apply)⟩
  let j := Nat.find D
  have hj : n < length j := Nat.find_spec D
  have J : j≠0 := by
    intro E
    rw [E] at hj
    simp [length] at hj
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero J
  refine ⟨k,le_of_not_gt (Nat.find_min D ?_),(by simpa [hk] using hj)⟩
  omega

theorem quotient_size {n k : ℕ} (hn : length k≤n) (hN : n<length (k+1)) :
    let b := n/length k
    0<b ∧ b≤branching k ∧ b*length k≤n ∧ n≤2*(b*length k) := by
  dsimp
  have hl := length_pos k
  have H : 0<n/length k := Nat.div_pos hn hl
  have bnd : n/length k < branching k := by
    apply (Nat.div_lt_iff_lt_mul hl).mpr
    exact hN
  have P := Nat.mod_add_div n (length k)
  have M := Nat.mod_lt n hl
  have R : length k≤n/length k*length k := by
    simpa using Nat.mul_le_mul_right (length k) (show 1≤n/length k by omega)
  refine ⟨H,bnd.le,Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.mul_comm (length k) (n/length k)] at P
  omega

#print axioms prefix_observation
#print axioms scale_exists
#print axioms quotient_size
end NishimoriOrder

namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal Topology

def slack (k : ℕ) := Real.exp (-((k:ℝ)+1)^2) + badProb (k+1)/2

theorem volume_round_bound (k b : ℕ) {α β : ℝ} (ha : 0≤α) (hb : 0≤β)
    (hp : 0<b) (hcap : b≤branching k)
    (h : ∀ j, neededTailLog j ≤ β^2*edgeScale α j)
    (x : Spin (Fin (b*length k))) :
    gaussianVector (blockMean α β x) (blockFail (sigma (k+1)) (partialEstimator α k b) x) ≤
      ENNReal.ofReal (slack k) := by
  let t := ⌊eta k*(b:ℝ)⌋₊ + 1
  have hcount (z : ℕ) (hz : z<t) : (z:ℝ)≤eta k*b :=
    (Nat.le_floor_iff (mul_nonneg (eta_bounds k).1 (Nat.cast_nonneg b))).mp
      (Nat.le_of_lt_succ hz)
  have H := partialRound_failure k b t ha hb hp hcount (actual_block_failure ha hb h k) x
  refine H.trans ?_
  let a := Real.exp (-((k:ℝ)+1)^2)
  have R : (b:ℝ)*badProb k≤a := by
    calc
      _ ≤ (branching k:ℝ)*badProb k := mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (Real.exp_pos _).le
      _ = Real.exp (Real.log (branching k:ℝ)-10*((k:ℝ)+1)^2) := by
        rw [badProb,sub_eq_add_neg,Real.exp_add,Real.exp_log (by exact_mod_cast branching_pos k)]
        ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (bad_scale_log k)
  have K : ((b:ℝ≥0∞)*ENNReal.ofReal (badProb k))^t ≤ ENNReal.ofReal a := by
    have S : (b:ℝ≥0∞)*ENNReal.ofReal (badProb k) ≤ ENNReal.ofReal a := by
      have X := ENNReal.ofReal_le_ofReal R
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg b),ENNReal.ofReal_natCast] at X
    have a1 : a≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have S1 : (b:ℝ≥0∞)*ENNReal.ofReal (badProb k) ≤ 1 := S.trans (by simpa using ENNReal.ofReal_le_ofReal a1)
    exact (pow_le_pow_right_of_le_one' S1 (show 1≤t by omega)).trans (by simpa using S)
  have L : (b:ℝ)^2*Real.exp (-(β^2*((length k:ℝ)^(2-α)/(b:ℝ)^α))) ≤ badProb (k+1)/2 := by
    have hb1 : (0:ℝ)<b := by exact_mod_cast hp
    have hb2 : (b:ℝ)≤branching k := by exact_mod_cast hcap
    have hl : 0< (length k:ℝ) := by exact_mod_cast length_pos k
    have hden := Real.rpow_le_rpow hb1.le hb2 ha
    have Hdiv : (length k:ℝ)^(2-α)/(branching k:ℝ)^α ≤ (length k:ℝ)^(2-α)/(b:ℝ)^α :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hl.le _) (Real.rpow_pos_of_pos hb1 _) hden
    have P := mul_le_mul_of_nonneg_left Hdiv (sq_nonneg β)
    calc
      _ ≤ (branching k:ℝ)^2*Real.exp (-(β^2*edgeScale α k)) := by
        apply mul_le_mul (pow_le_pow_left₀ hb1.le hb2 _) (Real.exp_le_exp.mpr (neg_le_neg P)) (Real.exp_pos _).le (sq_nonneg _)
      _ ≤ _ := cross_union_budget k _ (h k)
  have Q := ENNReal.ofReal_le_ofReal L
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg b),ENNReal.ofReal_natCast] at Q
  have EQ : ENNReal.ofReal a + ENNReal.ofReal (badProb (k+1)/2) = ENNReal.ofReal (slack k) := by
    have hS : 0≤badProb (k+1)/2 := by unfold badProb; positivity
    rw [← ENNReal.ofReal_add (show 0≤a by exact (Real.exp_pos _).le) hS]
    rfl
  rw [← EQ]
  exact add_le_add K Q

#print axioms volume_round_bound
end NishimoriOrder
