import LondonActualSylvesterNorm

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {ι:Type*} [Fintype ι]

def matrixAct (X:ι→ι→ℝ) (v:ι→ℝ) (i:ι):ℝ:=∑ j,X i j*v j

/-- Actual uniform weighted operator form estimate
X A X ≤ (κ/(2g))² A, using the exact Laplace kernel. -/
theorem actual_sylvester_weighted_form (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ:ℝ} (hg:0<g) (hκ:0≤κ) (ha:∀ i,g≤a i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (v:ι→ℝ):
    weightedSq a (matrixAct (sylvesterCoeff a K) v)≤
      (κ/(2*g))^2*weightedSq a v := by
  let q:=fun j=>Real.sqrt (a j)*v j
  let z:=fun i=>Real.sqrt (a i)*matrixAct (sylvesterCoeff a K) v i
  have hap:∀i,0<a i:=fun i=>hg.trans_le (ha i)
  have hEq:∀i,matrixAct (sylvesterWeighted a K) q i=z i:=by
    intro i
    unfold z matrixAct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold sylvesterWeighted q
    have h:0<Real.sqrt (a j):=Real.sqrt_pos.2 (hap j)
    field_simp [h.ne']
  have hQ:euclidSq q=weightedSq a v:=by
    unfold euclidSq weightedSq q
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,Real.sq_sqrt (hap j).le]
  have hZ:euclidSq z=weightedSq a (matrixAct (sylvesterCoeff a K) v):=by
    unfold euclidSq weightedSq z
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,Real.sq_sqrt (hap j).le]
  have hPair:tensorPair (sylvesterWeighted a K) z q=euclidSq z:=by
    unfold tensorPair euclidSq
    apply Finset.sum_congr rfl
    intro i _
    calc
      _=z i*matrixAct (sylvesterWeighted a K) q i:=by
        unfold matrixAct
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=_:=by rw [hEq];ring
  have H:=actual_sylvester_pair_norm a K hg hκ ha hK z q
  rw [hPair,abs_of_nonneg (actual_euclidSq_nonneg z)] at H
  rw [←hZ,←hQ]
  by_cases hz:euclidSq z=0
  · rw [hz]
    exact mul_nonneg (sq_nonneg _) (actual_euclidSq_nonneg q)
  have hz':0<euclidSq z:=lt_of_le_of_ne (actual_euclidSq_nonneg z) (Ne.symm hz)
  have hsz:0<Real.sqrt (euclidSq z):=Real.sqrt_pos.2 hz'
  have hs:=Real.sq_sqrt (actual_euclidSq_nonneg z)
  have hsq:Real.sqrt (euclidSq q)^2=euclidSq q:=Real.sq_sqrt (actual_euclidSq_nonneg q)
  have hsmall:Real.sqrt (euclidSq z)≤κ/(2*g)*Real.sqrt (euclidSq q):=by
    apply (mul_le_mul_right hsz).mp
    nlinarith only [H,hs]
  have hs2:=pow_le_pow_left₀ hsz.le hsmall 2
  rw [hs,mul_pow,hsq] at hs2
  exact hs2

variable {η:Type*} [Fintype η]

def modeAct (X:ι→ι→ℝ) (v:ι→η→ℝ) (i:ι) (k:η):ℝ:=∑ j,X i j*v j k

def modeEnergy (a:ι→ℝ) (v:ι→η→ℝ):ℝ:=∑ i,a i*euclidSq (v i)

lemma actual_mode_energy_nonneg (a:ι→ℝ) (v:ι→η→ℝ) (ha:∀i,0≤a i):
    0≤modeEnergy a v:=Finset.sum_nonneg (fun i _=>mul_nonneg (ha i) (actual_euclidSq_nonneg _))

lemma actual_mode_energy_transpose (a:ι→ℝ) (v:ι→η→ℝ):
    modeEnergy a v=∑ k,weightedSq a (fun i=>v i k):=by
  unfold modeEnergy euclidSq weightedSq
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Literal vector-valued form from the identical scalar operator bound
on every finite orthonormal coordinate. A finite family of Hilbert
vectors admits such a common orthonormal span (standard realization). -/
theorem actual_sylvester_vector_form (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ:ℝ} (hg:0<g) (hκ:0≤κ) (ha:∀ i,g≤a i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (v:ι→η→ℝ):
    modeEnergy a (modeAct (sylvesterCoeff a K) v)≤(κ/(2*g))^2*modeEnergy a v:=by
  rw [actual_mode_energy_transpose,actual_mode_energy_transpose,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact actual_sylvester_weighted_form a K hg hκ ha hK (fun i=>v i k)

#print axioms actual_sylvester_weighted_form
#print axioms actual_sylvester_vector_form
end
end LondonLower
