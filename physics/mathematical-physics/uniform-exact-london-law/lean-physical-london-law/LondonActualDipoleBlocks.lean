import LondonActualHilbertDipole

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I S:Type*} [Fintype I]

def londonLowerBlock (P Q X:H→ₗ[ℝ]H):H→ₗ[ℝ]H:=P.comp (X.comp Q)
def londonRaiseBlock (P Q X:H→ₗ[ℝ]H):H→ₗ[ℝ]H:=Q.comp (X.comp P)
def londonExcitedBlock (Q X:H→ₗ[ℝ]H):H→ₗ[ℝ]H:=Q.comp (X.comp Q)

/-- No ground-ground dipole term by parity; literal three-block
operator decomposition from P+Q=I on the actual Hilbert wave. -/
theorem actual_london_dipole_three_blocks (P Q X:H→ₗ[ℝ]H)
    (hPQ:∀v,P v+Q v=v)(hZero:∀v,P (X (P v))=0)(v:H):
    X v=londonLowerBlock P Q X v+londonRaiseBlock P Q X v+londonExcitedBlock Q X v:=by
  unfold londonLowerBlock londonRaiseBlock londonExcitedBlock
  simp only [LinearMap.comp_apply]
  calc
    X v=P (X v)+Q (X v):=(hPQ _).symm
    _=P (X (P v+Q v))+Q (X (P v+Q v)):=by rw [hPQ v]
    _=P (X (Q v))+Q (X (P v))+Q (X (Q v)):=by
      simp only [map_add,hZero,zero_add]
      abel

theorem actual_london_lower_block_norm (P Q X:H→ₗ[ℝ]H){ell:ℝ}
    (hP:∀v,‖P v‖≤‖v‖)(hX:∀v,‖X v‖≤ell*‖v‖)(v:H):
    ‖londonLowerBlock P Q X v‖≤ell*‖Q v‖:=
  (hP _).trans (hX _)

theorem actual_london_excited_block_norm (Q X:H→ₗ[ℝ]H){ell:ℝ}
    (hQ:∀v,‖Q v‖≤‖v‖)(hX:∀v,‖X v‖≤ell*‖v‖)(v:H):
    ‖londonExcitedBlock Q X v‖≤ell*‖Q v‖:=
  (hQ _).trans (hX _)

def londonNonpairAction (b bd c:I→H→ₗ[ℝ]H)(i j:I)(v:H):H:=
  b i (bd j v)+bd i (b j v)+b i (c j v)+c i (b j v)+
    bd i (c j v)+c i (bd j v)+c i (c j v)

theorem actual_london_nonpair_subtract (X b bd c:I→H→ₗ[ℝ]H)
    (hX:∀i v,X i v=b i v+bd i v+c i v)(i j:I)(v:H):
    X i (X j v)-(b i (b j v)+bd i (bd j v))=
      londonNonpairAction b bd c i j v:=by
  rw [hX j,hX i]
  simp only [map_add,londonNonpairAction]
  abel

def londonNonpairExpectation (T:I→I→ℝ)(b bd c:I→H→ₗ[ℝ]H)(v:H):ℝ:=
  ∑i,∑j,T i j*inner ℝ v (londonNonpairAction b bd c i j v)

/-- Actual nonpair expectation transforms into seven controlled
Hilbert pairings. Reordering assumed only on physically distinct
sites, with zero same-site coefficients. -/
theorem actual_london_nonpair_expectation (site:I→S)(T:I→I→ℝ)
    (hSite:∀i j,site i=site j→T i j=0)
    (b bd c:I→H→ₗ[ℝ]H)
    (hAdj:∀i u v,inner ℝ u (bd i v)=inner ℝ (b i u) v)
    (hSelf:∀i u v,inner ℝ u (c i v)=inner ℝ (c i u) v)
    (hComm1:∀i j,site i≠site j→∀v,b i (bd j v)=bd j (b i v))
    (hComm2:∀i j,site i≠site j→∀v,b i (c j v)=c j (b i v))
    (hComm3:∀i j,site i≠site j→∀v,c i (bd j v)=bd j (c i v))
    (v:H):
    let B:=fun i=>b i v
    let C:=fun i=>c i v
    londonNonpairExpectation T b bd c v=
      2*londonHilbertTensorPair T B B+
      2*londonHilbertTensorPair T B C+
      2*londonHilbertTensorPair T C B+londonHilbertTensorPair T C C:=by
  let B:=fun i=>b i v
  let C:=fun i=>c i v
  have H(i j:I):T i j*inner ℝ v (londonNonpairAction b bd c i j v)=
      2*(T i j*inner ℝ (B i) (B j))+
      2*(T i j*inner ℝ (B i) (C j))+
      2*(T i j*inner ℝ (C i) (B j))+T i j*inner ℝ (C i) (C j):=by
    by_cases h:site i=site j
    · simp [hSite i j h]
    · have e1:inner ℝ v (b i (bd j v))=inner ℝ (b j v) (b i v):=
        (congrArg (inner ℝ v) (hComm1 i j h v)).trans (hAdj j v (b i v))
      have e2:=hAdj i v (b j v)
      have e3:inner ℝ v (b i (c j v))=inner ℝ (c j v) (b i v):=
        (congrArg (inner ℝ v) (hComm2 i j h v)).trans (hSelf j v (b i v))
      have e4:=hSelf i v (b j v)
      have e5:=hAdj i v (c j v)
      have e6:inner ℝ v (c i (bd j v))=inner ℝ (b j v) (c i v):=
        (congrArg (inner ℝ v) (hComm3 i j h v)).trans (hAdj j v (c i v))
      have e7:=hSelf i v (c j v)
      unfold londonNonpairAction
      simp only [inner_add_right]
      rw [e1,e2,e3,e4,e5,e6,e7]
      have hBB:=real_inner_comm (b j v) (b i v)
      have hBC:=real_inner_comm (c j v) (b i v)
      have hCB:=real_inner_comm (b j v) (c i v)
      unfold B C
      rw [hBB,hBC,hCB]
      ring
  unfold londonNonpairExpectation londonHilbertTensorPair
  simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

#print axioms actual_london_dipole_three_blocks
#print axioms actual_london_lower_block_norm
#print axioms actual_london_excited_block_norm
#print axioms actual_london_nonpair_subtract
#print axioms actual_london_nonpair_expectation
end
end LondonLower
