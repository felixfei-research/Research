import LondonActualPositiveSquare
import LondonActualDefectField

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {ι η:Type*} [Fintype ι] [Fintype η] [DecidableEq ι]

lemma actual_mode_energy_scale (a:ι→ℝ) (v:ι→η→ℝ) (α:ℝ):
    modeEnergy (fun i=>α*a i) v=α*modeEnergy a v:=by
  unfold modeEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pay the entire normal-order term with a fixed fraction of the
original excitation energy, and retain the pair trace with exact 1/2. -/
theorem actual_finite_neutral_lower (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ mass α δ:ℝ} (hg:0<g) (hκ:0≤κ) (hm:0≤mass)
    (ha0:∀i,0≤a i) (ha:∀i,g≤α*a i)
    (hBudget:(1+(κ/(2*g))^2)*α≤1-δ)
    (hSym:∀i j,K i j=K j i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (b c:ι→η→ℝ)
    (hPair:∀i j,rowDot (b i) (c j)=rowDot (b j) (c i))
    (hCCR:∀j l,rowDot (c j) (c l)=rowDot (b l) (b j)+(if j=l then mass else 0)):
    -mass*(1/2:ℝ)*(∑ i,∑ j,(K i j)^2/(α*a i+α*a j)) ≤
      (1-δ)*modeEnergy a b+pairCreationForm K b c := by
  have H:=actual_finite_boson_positive_square (fun i=>α*a i) K hg hκ hm ha hSym hK b c hPair hCCR
  rw [actual_mode_energy_scale] at H
  have H1:=mul_le_mul_of_nonneg_right hBudget (actual_mode_energy_nonneg a b ha0)
  exact H.trans (by nlinarith only [H1])

variable {S:Type*} [Fintype S] [DecidableEq S]

def orderedPairWeight (r:S→S→ℝ) (N:Finset S):ℝ:=
  ∑ i∈N,∑ j∈N.erase i,((r i j)^6)⁻¹

def londonWeight (r:S→S→ℝ):ℝ:=(1/2:ℝ)*orderedPairWeight r Finset.univ

lemma actual_london_weight_nonnegative (r:S→S→ℝ):0≤londonWeight r:=by
  unfold londonWeight orderedPairWeight
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  positivity

/-- Actual subset of neutral ordered site pairs cannot exceed the full
positive pair weight, without a bound on site number or diameter. -/
theorem actual_neutral_pair_weight_le (r:S→S→ℝ) (N:Finset S):
    (1/2:ℝ)*orderedPairWeight r N≤londonWeight r:=by
  unfold londonWeight orderedPairWeight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hInner(i:S):(∑ j∈N.erase i,((r i j)^6)⁻¹)≤
      ∑ j∈Finset.univ.erase i,((r i j)^6)⁻¹:=by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ j⟩
    · intro j _ _
      positivity
  calc
    _≤∑ i∈N,∑ j∈Finset.univ.erase i,((r i j)^6)⁻¹:=Finset.sum_le_sum (fun i _=>hInner i)
    _≤_:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      exact Finset.sum_nonneg (fun j _=>by positivity)

/-- Ordered finite-mode trace is bounded directly by actual per-pair
resolvent calibration. The per-pair estimate is the explicit
hydrogen-pair strong-resolvent physical input. -/
theorem actual_pair_trace_relative (r:S→S→ℝ) (N:Finset S)
    (site:ι→S) (a:ι→ℝ) (K:ι→ι→ℝ) {C:ℝ} (hC:0≤C)
    (hSite:∀ i,site i∈N)
    (hZero:∀ i j,site i=site j→K i j=0)
    (hPair:∀ i∈N,∀ j∈N.erase i,
      (∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v∈Finset.univ.filter (fun v=>site v=j),
        (K u v)^2/(a u+a v))≤C*((r i j)^6)⁻¹):
    (1/2:ℝ)*(∑ u,∑ v,(K u v)^2/(a u+a v))≤C*londonWeight r := by
  let F:=fun u v=>(K u v)^2/(a u+a v)
  have hSplit(u:ι):(∑ v,F u v)=∑ j∈N.erase (site u),∑ v∈Finset.univ.filter (fun v=>site v=j),F u v:=by
    -- Fiber decomposition over actual neutral labels; same-site entries zero.
    have E:(∑ j∈N,∑ v∈Finset.univ.filter (fun v=>site v=j),F u v)=∑ v,F u v:=by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single (site v)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact (h (hSite v)).elim
    have hZ:(∑ v∈Finset.univ.filter (fun v=>site v=site u),F u v)=0:=by
      apply Finset.sum_eq_zero
      intro v hv
      have H:=hZero u v (Finset.mem_filter.mp hv).2.symm
      simp [F,H]
    rw [←E,←Finset.sum_erase_add _ _ (hSite u),hZ,add_zero]
  have hTotal:(∑ u,∑ v,F u v)=
      ∑ i∈N,∑ j∈N.erase i,
        ∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v∈Finset.univ.filter (fun v=>site v=j),F u v:=by
    have E:(∑ i∈N,∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v,F u v)=∑u,∑v,F u v:=by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_eq_single (site u)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact (h (hSite u)).elim
    rw [←E]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _=∑ u∈Finset.univ.filter (fun u=>site u=i),∑ j∈N.erase i,∑ v∈Finset.univ.filter (fun v=>site v=j),F u v:=by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hSplit u,(Finset.mem_filter.mp hu).2]
      _=_:=Finset.sum_comm
  change (1/2:ℝ)*(∑u,∑v,F u v)≤_
  rw [hTotal]
  have H:(∑ i∈N,∑ j∈N.erase i,
        ∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v∈Finset.univ.filter (fun v=>site v=j),F u v)≤
      C*orderedPairWeight r N:=by
    unfold orderedPairWeight
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hPair i hi j hj
  have H1:=mul_le_mul_of_nonneg_left H (by norm_num:0≤(1/2:ℝ))
  have H2:=mul_le_mul_of_nonneg_left (actual_neutral_pair_weight_le r N) hC
  nlinarith only [H1,H2]

#print axioms actual_finite_neutral_lower
#print axioms actual_neutral_pair_weight_le
#print axioms actual_pair_trace_relative
end
end LondonLower
