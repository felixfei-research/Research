import LondonActualDefectSelfLedger

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Exactly one half of genuine pair repulsion within an ionic cell.
One fourth of the ordered distinct electron-pair sum. -/
def londonIonicReservedRepulsion (z:J→E)(home:J→Option I)(i:I):ℝ:=
  (1/4:ℝ)*∑a∈Finset.univ.filter (fun j=>home j=some i),
    ∑b∈(Finset.univ.filter (fun j=>home j=some i)).erase a,londonCoulombKernel (z a) (z b)

theorem actual_london_ionic_reserved_nonnegative (z:J→E)(home:J→Option I)(i:I):
    0≤londonIonicReservedRepulsion z home i:=by
  unfold londonIonicReservedRepulsion
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>inv_nonneg.mpr (norm_nonneg _)))

/-- Actual reserved pair count and genuine distance ≤2ℓ imply the
precise n(n−1)/(8ℓ) cost, with no assumption on uniform cell size. -/
theorem actual_london_ionic_reserved_lower
    (y:I→E)(z:J→E)(home:J→Option I)(ell:I→ℝ)
    (hAssigned:∀j i,home j=some i→dist (z j) (y i)≤ell i)
    (hNe:∀a b:J,a≠b→z a≠z b)(i:I)(hn:2≤londonIonicElectronCount home i):
    (londonIonicElectronCount home i:ℝ)*((londonIonicElectronCount home i:ℝ)-1)/(8*ell i)≤
      londonIonicReservedRepulsion z home i:=by
  let T:=Finset.univ.filter (fun j:J=>home j=some i)
  have hT:T.card=londonIonicElectronCount home i:=rfl
  have hCard:1≤T.card:=by omega
  have hPair(a b:J)(ha:a∈T)(hb:b∈T.erase a):1/(2*ell i)≤londonCoulombKernel (z a) (z b):=by
    have h1:=hAssigned a i (Finset.mem_filter.mp ha).2
    have h2:=hAssigned b i (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
    have ht:=dist_triangle (z a) (y i) (z b)
    rw [dist_comm (y i) (z b)] at ht
    have hdist:dist (z a) (z b)≤2*ell i:=by linarith only [h1,h2,ht]
    have hp:0<dist (z a) (z b):=dist_pos.mpr (hNe a b (Ne.symm (Finset.mem_erase.mp hb).1))
    unfold londonCoulombKernel
    rw [←dist_eq_norm,one_div]
    exact inv_anti₀ hp hdist
  have H: (∑a∈T,∑b∈T.erase a,1/(2*ell i))≤∑a∈T,∑b∈T.erase a,londonCoulombKernel (z a) (z b):=
    Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>hPair a b ha hb))
  have hSum:(∑a∈T,∑b∈T.erase a,1/(2*ell i))=
      (T.card:ℝ)*((T.card:ℝ)-1)*(1/(2*ell i)):=by
    have H1:(∑a∈T,∑b∈T.erase a,1/(2*ell i))=
        ∑a∈T,((T.card:ℝ)-1)*(1/(2*ell i)):=by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem ha,Nat.cast_sub hCard,Nat.cast_one]
    rw [H1,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hSum,hT] at H
  unfold londonIonicReservedRepulsion
  change _≤(1/4:ℝ)*∑a∈T,∑b∈T.erase a,londonCoulombKernel (z a) (z b)
  exact (show _=(1/4:ℝ)*((londonIonicElectronCount home i:ℝ)*((londonIonicElectronCount home i:ℝ)-1)*(1/(2*ell i))) by ring).trans_le
    (mul_le_mul_of_nonneg_left H (by norm_num))

#print axioms actual_london_ionic_reserved_nonnegative
#print axioms actual_london_ionic_reserved_lower
end
end LondonLower
