import LondonActualDipoleBlocks

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S:Type*} [Fintype S]

lemma actual_london_site_vector_budget (s ell:S→ℝ)(Q:S→H→ₗ[ℝ]H)(u:S×Fin 3→H)(v:H)
    (hs:∀i,0<s i)(hEll:∀i,0≤ell i){σ:ℝ}(hσ:0≤σ)
    (hSmall:∀i,(s i^3)⁻¹*(ell i)^2≤σ)
    (hU:∀i,‖u i‖≤ell i.1*‖Q i.1 v‖):
    londonHilbertSq (fun i:S×Fin 3=>(s i.1^3)⁻¹) u≤
      3*σ*(∑i,‖Q i v‖^2):=by
  unfold londonHilbertSq
  rw [Fintype.sum_prod_type]
  have h1(i:S)(k:Fin 3):(s i^3)⁻¹*‖u (i,k)‖^2≤σ*‖Q i v‖^2:=by
    have h2:=pow_le_pow_left₀ (norm_nonneg _) (hU (i,k)) 2
    rw [mul_pow] at h2
    have h3:=mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (pow_nonneg (hs i).le 3))
    have h4:=mul_le_mul_of_nonneg_right (hSmall i) (sq_nonneg ‖Q i v‖)
    nlinarith only [h3,h4]
  calc
    _≤∑i:S,∑k:Fin 3,σ*‖Q i v‖^2:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun k _=>h1 i k))
    _=3*σ*(∑i,‖Q i v‖^2):=by
      simp [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      ring

/-- The dimension-independent physical scalar tensor bound controls all
seven actual nonpair dipole blocks on arbitrary Hilbert waves using
only the total local excitation. No sum of absolute dipole rows. -/
theorem actual_london_nonpair_relative_bound
    (s ell:S→ℝ)(T:(S×Fin 3)→(S×Fin 3)→ℝ)
    (P Q:S→H→ₗ[ℝ]H)(X:S×Fin 3→H→ₗ[ℝ]H)(v:H)
    {C σ:ℝ}(hC:0≤C)(hσ:0≤σ)(hs:∀i,0<s i)(hEll:∀i,0≤ell i)
    (hSmall:∀i,(s i^3)⁻¹*(ell i)^2≤σ)
    (hBound:∀p q:S×Fin 3→ℝ,|tensorPair T p q|≤C*
      Real.sqrt (weightedSq (fun i:S×Fin 3=>(s i.1^3)⁻¹) p)*
      Real.sqrt (weightedSq (fun i:S×Fin 3=>(s i.1^3)⁻¹) q))
    (hSite:∀i j:(S×Fin 3),i.1=j.1→T i j=0)
    (hP:∀i u,‖P i u‖≤‖u‖)(hQ:∀i u,‖Q i u‖≤‖u‖)
    (hX:∀i u,‖X i u‖≤ell i.1*‖u‖)
    (hPQ:∀i u,P i u+Q i u=u)(hZero:∀i u,P i.1 (X i (P i.1 u))=0)
    (hAdj:∀i u z,inner ℝ u (londonRaiseBlock (P i.1) (Q i.1) (X i) z)=
      inner ℝ (londonLowerBlock (P i.1) (Q i.1) (X i) u) z)
    (hSelf:∀i u z,inner ℝ u (londonExcitedBlock (Q i.1) (X i) z)=
      inner ℝ (londonExcitedBlock (Q i.1) (X i) u) z)
    (hComm1:∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonLowerBlock (P i.1) (Q i.1) (X i) (londonRaiseBlock (P j.1) (Q j.1) (X j) u)=
      londonRaiseBlock (P j.1) (Q j.1) (X j) (londonLowerBlock (P i.1) (Q i.1) (X i) u))
    (hComm2:∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonLowerBlock (P i.1) (Q i.1) (X i) (londonExcitedBlock (Q j.1) (X j) u)=
      londonExcitedBlock (Q j.1) (X j) (londonLowerBlock (P i.1) (Q i.1) (X i) u))
    (hComm3:∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonExcitedBlock (Q i.1) (X i) (londonRaiseBlock (P j.1) (Q j.1) (X j) u)=
      londonRaiseBlock (P j.1) (Q j.1) (X j) (londonExcitedBlock (Q i.1) (X i) u)):
    let b:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
    let bd:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
    |(1/2:ℝ)*(∑i,∑j,T i j*inner ℝ v (X i (X j v)-(b i (b j v)+bd i (bd j v))))|≤
      (21/2:ℝ)*C*σ*(∑i,‖Q i v‖^2):=by
  let b:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
  let bd:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
  let c:=fun i:S×Fin 3=>londonExcitedBlock (Q i.1) (X i)
  let B:=fun i=>b i v
  let D:=fun i=>c i v
  let w:=fun i:S×Fin 3=>(s i.1^3)⁻¹
  let U:=3*σ*(∑i,‖Q i v‖^2)
  have hU:0≤U:=by unfold U;positivity
  have hw:∀i,0≤w i:=fun i=>inv_nonneg.mpr (pow_nonneg (hs i.1).le _)
  have hB:londonHilbertSq w B≤U:=actual_london_site_vector_budget s ell Q B v hs hEll hσ hSmall
    (fun i=>actual_london_lower_block_norm _ _ _ (hP i.1) (hX i) v)
  have hD:londonHilbertSq w D≤U:=actual_london_site_vector_budget s ell Q D v hs hEll hσ hSmall
    (fun i=>actual_london_excited_block_norm _ _ (hQ i.1) (hX i) v)
  have hb (a d:S×Fin 3→H)(ha:londonHilbertSq w a≤U)(hd:londonHilbertSq w d≤U):
      |londonHilbertTensorPair T a d|≤C*U:=by
    have h:=actual_london_hilbert_tensor_bound w T hw hC hBound a d
    have H1:=mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg U)
    rw [←pow_two,Real.sq_sqrt hU] at H1
    exact h.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left H1 hC)
  have HBB:=abs_le.mp (hb B B hB hB)
  have HBD:=abs_le.mp (hb B D hB hD)
  have HDB:=abs_le.mp (hb D B hD hB)
  have HDD:=abs_le.mp (hb D D hD hD)
  have hDec(i:S×Fin 3)(u:H):X i u=b i u+bd i u+c i u:=
    actual_london_dipole_three_blocks _ _ _ (hPQ i.1) (hZero i) u
  have hSub(i j:S×Fin 3):X i (X j v)-(b i (b j v)+bd i (bd j v))=londonNonpairAction b bd c i j v:=
    actual_london_nonpair_subtract X b bd c hDec i j v
  change |(1/2:ℝ)*(∑i,∑j,T i j*inner ℝ v (X i (X j v)-(b i (b j v)+bd i (bd j v))))|≤_
  simp_rw [hSub]
  change |(1/2:ℝ)*londonNonpairExpectation T b bd c v|≤_
  rw [actual_london_nonpair_expectation Prod.fst T hSite b bd c hAdj hSelf hComm1 hComm2 hComm3 v]
  change |(1/2:ℝ)*(2*londonHilbertTensorPair T B B+2*londonHilbertTensorPair T B D+
    2*londonHilbertTensorPair T D B+londonHilbertTensorPair T D D)|≤_
  have hUeq:(21/2:ℝ)*C*σ*(∑i,‖Q i v‖^2)=(7/2:ℝ)*C*U:=by unfold U;ring
  rw [hUeq]
  apply abs_le.mpr
  constructor <;> linarith only [HBB.1,HBB.2,HBD.1,HBD.2,HDB.1,HDB.2,HDD.1,HDD.2]

#print axioms actual_london_site_vector_budget
#print axioms actual_london_nonpair_relative_bound
end
end LondonLower
