import IwaniecActualHodgeCanonicalFamily
import IwaniecActualHodgeRestrictionNorms
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin

theorem actual_isometric_map_norm_from_nonzero {𝕜 E:Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A:E→L[𝕜]E)
    (hA:∀ x,‖A x‖=‖x‖) (hE:∃ x:E,0<‖x‖) : ‖A‖=1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound A zero_le_one (fun x=>by rw [hA,one_mul])
  · obtain ⟨x,hx⟩:=hE
    have h:=A.le_opNorm x
    rw [hA] at h
    exact (mul_le_mul_right hx).mp (by simpa using h : 1*‖x‖≤‖A‖*‖x‖)

variable (m:ℕ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
variable (p:ℝ≥0∞) [Fact (1≤p)] (hp:1<p) (hpt:p≠⊤)
local notation "L" => Lp W p (volume:Measure V)
local notation "T" => actualHodgeLpCanonical m p hp hpt
local notation "hT" => actual_Hodge_canonical_agreement m p hp hpt

include hp hpt

def actualCanonicalComplexDegree (k:ℕ) : actualComplexDegreeLp (n:=m+1) p k→L[ℂ]actualComplexDegreeLp (n:=m+1) p k := actualComplexHodgeDegreeRestriction p hpt T hT k

def actualCanonicalRealDegree (k:ℕ) : actualRealDegreeLp (n:=m+1) p k→L[ℝ]actualRealDegreeLp (n:=m+1) p k := actualRealHodgeDegreeRestriction p hpt T hT k

def actualCanonicalReal : actualRealLpSubmodule (n:=m+1) p→L[ℝ]actualRealLpSubmodule (n:=m+1) p := actualRealHodgeRestriction p hpt T hT

theorem actual_Hodge_canonical_complex_degree_norm (k:ℕ) (hk:k≤m+2) :
    ‖actualCanonicalComplexDegree m p hp hpt k‖=
      if k=0∨k=m+2 then 1 else actualHodgeSharpConstant p.toReal := by
  let A:=actualCanonicalComplexDegree m p hp hpt k
  split_ifs with h
  · apply actual_isometric_map_norm_from_nonzero A (actual_complex_Hodge_degree_endpoints p hpt T hT k h)
    obtain ⟨f,hf,hNZ⟩:=actual_real_degree_Lp_nonzero (n:=m+1) p k hk
    have hm:f∈actualComplexDegreeLp p k:=((actual_real_degree_Lp_mem_iff p k f).mp hf).1 |>
      (actual_complex_degree_Lp_mem_iff p k f).mpr
    exact ⟨⟨f,hm⟩,hNZ⟩
  · have hk0:k≠0:=fun h0=>h (Or.inl h0)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0
    have hj:j≤m:=by omega
    apply le_antisymm
    · exact (actual_complex_Hodge_degree_norm_upper p hpt T hT (j+1)).trans_eq
        (actual_Hodge_canonical_sharp m p hp hpt)
    · by_contra hn
      obtain ⟨f,hf,hNZ,hR⟩:=actual_Hodge_canonical_degree_real_witness m p hp hpt j hj ‖A‖
        (norm_nonneg A) (lt_of_not_ge hn)
      have hm:f∈actualComplexDegreeLp p (j+1):=
        (actual_complex_degree_Lp_mem_iff p (j+1) f).mpr ((actual_real_degree_Lp_mem_iff p (j+1) f).mp hf).1
      let x:actualComplexDegreeLp p (j+1):=⟨f,hm⟩
      exact (not_lt_of_ge (A.le_opNorm x)) hR

theorem actual_Hodge_canonical_real_degree_norm (k:ℕ) (hk:k≤m+2) :
    ‖actualCanonicalRealDegree m p hp hpt k‖=
      if k=0∨k=m+2 then 1 else actualHodgeSharpConstant p.toReal := by
  let A:=actualCanonicalRealDegree m p hp hpt k
  split_ifs with h
  · apply actual_isometric_map_norm_from_nonzero A (actual_real_Hodge_degree_endpoints p hpt T hT k h)
    obtain ⟨f,hf,hNZ⟩:=actual_real_degree_Lp_nonzero (n:=m+1) p k hk
    exact ⟨⟨f,hf⟩,hNZ⟩
  · have hk0:k≠0:=fun h0=>h (Or.inl h0)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0
    have hj:j≤m:=by omega
    apply le_antisymm
    · exact (actual_real_Hodge_degree_norm_upper p hpt T hT (j+1)).trans_eq
        (actual_Hodge_canonical_sharp m p hp hpt)
    · by_contra hn
      obtain ⟨f,hf,hNZ,hR⟩:=actual_Hodge_canonical_degree_real_witness m p hp hpt j hj ‖A‖
        (norm_nonneg A) (lt_of_not_ge hn)
      let x:actualRealDegreeLp p (j+1):=⟨f,hf⟩
      exact (not_lt_of_ge (A.le_opNorm x)) hR

theorem actual_Hodge_canonical_real_full_norm :
    ‖actualCanonicalReal m p hp hpt‖=actualHodgeSharpConstant p.toReal := by
  let A:=actualCanonicalReal m p hp hpt
  apply le_antisymm
  · exact (actual_real_Hodge_norm_upper p hpt T hT).trans_eq
      (actual_Hodge_canonical_sharp m p hp hpt)
  · by_contra hn
    obtain ⟨f,hf,hNZ,hR⟩:=actual_Hodge_canonical_degree_real_witness m p hp hpt 0 (Nat.zero_le m) ‖A‖
      (norm_nonneg A) (lt_of_not_ge hn)
    have hm:f∈actualRealLpSubmodule p:=(actual_real_Lp_mem_iff p f).mpr ((actual_real_degree_Lp_mem_iff p 1 f).mp hf).2
    let x:actualRealLpSubmodule p:=⟨f,hm⟩
    exact (not_lt_of_ge (A.le_opNorm x)) hR

#print axioms IwaniecMartin.actual_isometric_map_norm_from_nonzero
#print axioms IwaniecMartin.actualCanonicalComplexDegree
#print axioms IwaniecMartin.actualCanonicalRealDegree
#print axioms IwaniecMartin.actualCanonicalReal
#print axioms IwaniecMartin.actual_Hodge_canonical_complex_degree_norm
#print axioms IwaniecMartin.actual_Hodge_canonical_real_degree_norm
#print axioms IwaniecMartin.actual_Hodge_canonical_real_full_norm
end IwaniecMartin
