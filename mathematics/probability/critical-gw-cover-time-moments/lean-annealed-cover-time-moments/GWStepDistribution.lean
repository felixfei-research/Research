import GWReturnQuenched
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

def completeMass (adj : V→V→Bool) (r : Option V) (z : WalkState V) : ℕ→ℝ≥0∞
  | 0 => ENNReal.ofReal (1-pathTail adj r 0 z)
  | k+1 => ENNReal.ofReal (hitAfter adj r z k)

theorem tail_tendsto_zero_of_block (adj : V→V→Bool) (r : Option V) (hd : ∀ x,degree adj x≠0)
    (k : ℕ) (hk : 0<k) (hc : ∀ x,tail adj r k (x,{x})≤(1/2:ℝ))
    (z : WalkState V) (hz : z.1∈z.2) :
    Tendsto (fun n=>pathTail adj r n z) atTop (𝓝 0) := by
  have hdv : Tendsto (fun n : ℕ=>n/k) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n*k)).mono fun j hj => (Nat.le_div_iff_mul_le hk).mpr hj
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).comp hdv
  refine squeeze_zero (fun n=>by rw [←tail_eq_pathTail]; exact tail_nonneg _ _ _ _) ?_ hp
  intro n
  rw [←tail_eq_pathTail]
  exact (tail_antitone_time adj r hd z (Nat.div_mul_le_self n k)).trans
    (tail_blocks adj r k (n/k) z hz (by norm_num) hc)

theorem completeMass_sum (adj : V→V→Bool) (r : Option V) (hd : ∀ x,degree adj x≠0)
    (k : ℕ) (hk : 0<k) (hc : ∀ x,tail adj r k (x,{x})≤(1/2:ℝ))
    (z : WalkState V) (hz : z.1∈z.2) :
    ∑' j,completeMass adj r z j=1 := by
  have hfin (n : ℕ) : (∑ j∈range (n+1),completeMass adj r z j) =
      ENNReal.ofReal (1-pathTail adj r n z) := by
    rw [sum_range_succ',completeMass]
    simp only [completeMass]
    rw [←ENNReal.ofReal_sum_of_nonneg fun i _=>hitAfter_nonneg adj r hd z i]
    have he := hitAfter_blockSum adj r z 0 n
    simp only [zero_add] at he
    rw [he,←ENNReal.ofReal_add]
    · ring_nf
    · simp_rw [←tail_eq_pathTail]
      exact sub_nonneg.mpr (tail_antitone_time adj r hd z (Nat.zero_le n))
    · rw [pathTail]; split <;> norm_num
  have ht : Tendsto (fun n=>ENNReal.ofReal (1-pathTail adj r n z)) atTop (𝓝 1) := by
    have hT0 : Tendsto (fun n=>1-pathTail adj r n z) atTop (𝓝 (1-(0:ℝ))) :=
      tendsto_const_nhds.sub (tail_tendsto_zero_of_block adj r hd k hk hc z hz)
    have hT := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT0
    simpa using hT
  have hA := (ENNReal.tendsto_nat_tsum (completeMass adj r z)).comp (tendsto_add_atTop_nat 1)
  have hB : Tendsto (fun n=>∑ j∈range (n+1),completeMass adj r z j) atTop (𝓝 1) :=
    ht.congr (fun n=>(hfin n).symm)
  exact tendsto_nhds_unique hA hB

def wordAdj {n : ℕ} (x : Word n) (i j : Fin (n+1)) : Bool :=
  decide ((wordGraph x).Adj i j)

theorem word_degree_nonzero {n : ℕ} (hn : 1≤n) (x : Word n) (hg : GoodWord x) :
    ∀ i,degree (wordAdj x) i≠0 := by
  intro i h0
  let b : Fin (n+1) := ⟨1,by omega⟩
  let j : Fin (n+1) := if i=0 then b else 0
  have hj : i≠j := by
    dsimp [j]
    split
    · rename_i hi
      rw [hi]
      exact fun h=>by have := congrArg Fin.val h; simp [b] at this
    · assumption
  obtain ⟨q⟩ := (wordGraph_connected x hg).preconnected i j
  have hq : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr
    (Nat.pos_of_ne_zero fun H=>hj (Walk.eq_of_length_eq_zero H))
  have he : ∃ a,(wordGraph x).Adj i a := ⟨_,q.adj_snd hq⟩
  obtain ⟨a,ha⟩ := he
  have hA : a∈Finset.univ.filter (fun y=>wordAdj x i y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [wordAdj,ha]⟩
  exact (Finset.card_pos.mpr ⟨a,hA⟩).ne' h0

def worstCoverMean {n : ℕ} (x : Word n) : ℝ≥0∞ :=
  if GoodWord x ∧ n≠0 then
    ⨆ i : Fin (n+1), ∑' j : ℕ, ENNReal.ofReal (tail (wordAdj x) none j (i,{i}))
  else 0

theorem worstCover_finite_partial {n : ℕ} {x : Word n} (hF : worstCoverMean x < ⊤)
    (hg : GoodWord x ∧ n≠0) (k : ℕ) (i : Fin (n+1)) :
    (∑ j∈range k,tail (wordAdj x) none j (i,{i}))≤(worstCoverMean x).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hF.ne).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>tail_nonneg _ _ _ _)]
  rw [worstCoverMean,if_pos hg]
  exact (ENNReal.sum_le_tsum _).trans (le_iSup (fun i : Fin (n+1)=>∑' j : ℕ, ENNReal.ofReal (tail (wordAdj x) none j (i,{i}))) i)

def normalizedStepScale (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)*Real.sqrt (n+1:ℕ)

theorem normalizedStepScale_one_le (n : ℕ) : 1≤normalizedStepScale n := by
  have hN : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast (show 1≤n+1 by omega)
  exact one_le_mul_of_one_le_of_one_le hN (by simpa using Real.sqrt_le_sqrt hN)

def wordCompleteMass {n : ℕ} (x : Word n) (ret : Bool) : ℕ→ℝ≥0∞ :=
  if GoodWord x ∧ n≠0 then completeMass (wordAdj x) (if ret then some 0 else none) (0,{0})
  else fun k=>if k=0 then 1 else 0

theorem wordCompleteMass_sum {n : ℕ} (x : Word n) (ret : Bool) (hF : worstCoverMean x<⊤) :
    ∑' k,wordCompleteMass x ret k=1 := by
  unfold wordCompleteMass
  split
  · rename_i h
    let M := (worstCoverMean x).toReal
    let k := ⌈4*M⌉₊+1
    have hk : 0<k := by dsimp [k]; omega
    have hsize : 4*M≤(k:ℝ) := by
      have he := Nat.le_ceil (4*M)
      dsimp [k]
      push_cast
      linarith
    have hd := word_degree_nonzero (by omega : 1≤n) x h.1
    exact completeMass_sum _ _ hd (2*k) (by omega)
      (doubled_block_completion _ _ hd k hk M (worstCover_finite_partial hF h k) hsize)
      (0,{0}) (by simp)
  · simp [tsum_eq_single (0:ℕ)]

#print axioms wordCompleteMass_sum
end GWCover
