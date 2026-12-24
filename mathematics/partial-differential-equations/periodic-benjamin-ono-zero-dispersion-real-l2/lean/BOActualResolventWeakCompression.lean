import BOActualCompressedResolvent
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Genuine second resolvent identity on the common dense operator
domain, followed by passage of the compression formula (5) through
weak scalar pairings. No product of weakly convergent operators. -/
set_option maxHeartbeats 2200000
noncomputable section
open ContinuousLinearMap Filter Topology
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_resolvent_perturbation_identity
    (D:Submodule ℂ H) (Az:D→ₗ[ℂ]H) (K R Q:H→L[ℂ]H) (d:ℂ)
    (qdom:∀ x,Q x∈D)
    (rleft:∀ y:D,R (Az y)=y)
    (qright:∀ x,Az ⟨Q x,qdom x⟩+d • K (Q x)=x) (x:H):
    Q x-R x= -(d • R (K (Q x))) := by
  have he:=congrArg R (qright x)
  rw [map_add,map_smul,rleft] at he
  rw [←he]
  abel

theorem actual_resolvent_perturbation_norm
    (D:Submodule ℂ H) (Az:D→ₗ[ℂ]H) (K R Q:H→L[ℂ]H) (d:ℂ)
    (qdom:∀ x,Q x∈D)
    (rleft:∀ y:D,R (Az y)=y)
    (qright:∀ x,Az ⟨Q x,qdom x⟩+d • K (Q x)=x):
    ‖Q-R‖≤‖d‖*‖R‖*‖K‖*‖Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖Q x-R x‖≤_
  rw [actual_resolvent_perturbation_identity D Az K R Q d qdom rleft qright x,norm_neg,norm_smul]
  calc
    _≤‖d‖*(‖R‖*‖K (Q x)‖):=mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
    _≤‖d‖*(‖R‖*(‖K‖*‖Q x‖)):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
    _≤‖d‖*(‖R‖*(‖K‖*(‖Q‖*‖x‖))):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring

def ActualWeakOperatorConvergence {ι:Type*} (l:Filter ι) (R:ι→H→L[ℂ]H) (T:H→L[ℂ]H):Prop:=
  ∀ x y,Tendsto (fun j=>actualPair (R j x) y) l (𝓝 (actualPair (T x) y))

theorem actual_weak_operator_small_norm_perturbation {ι:Type*} (l:Filter ι)
    (R Q:ι→H→L[ℂ]H) (T:H→L[ℂ]H)
    (hR:ActualWeakOperatorConvergence l R T)
    (hDiff:Tendsto (fun j=>‖Q j-R j‖) l (𝓝 0)):
    ActualWeakOperatorConvergence l Q T := by
  intro x y
  have hBound j:‖actualPair (Q j x) y-actualPair (R j x) y‖≤‖Q j-R j‖*‖x‖*‖y‖:=by
    unfold actualPair
    rw [←inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm ‖y‖]
      gcongr
      exact (Q j-R j).le_opNorm x)
  have ht:Tendsto (fun j=>‖actualPair (Q j x) y-actualPair (R j x) y‖) l (𝓝 0):=
    squeeze_zero (fun _=>norm_nonneg _) hBound (by simpa using (hDiff.mul_const ‖x‖).mul_const ‖y‖)
  have h0:Tendsto (fun j=>actualPair (Q j x) y-actualPair (R j x) y) l (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr ht
  simpa only [sub_add_cancel,zero_add] using h0.add (hR x y)

theorem actual_schur_scalar_pair
    (R Q B:H→L[ℂ]H) (k f g:H)
    (h:B.adjoint (R (B f))=Q f+
      (actualPair (R k) k)⁻¹ • actualRankOne (B.adjoint (R k)) (B.adjoint (R.adjoint k)) f):
    actualPair (R (B f)) (B g)=actualPair (Q f) g+
      actualPair (R (B f)) k * actualPair (R k) (B g)/(actualPair (R k) k) := by
  have he:=congrArg (fun x=>actualPair x g) h
  unfold actualRankOne at he
  unfold actualPair at he ⊢
  simp only [inner_add_right,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left] at he
  rw [he]
  ring

theorem actual_weak_compression_limit {ι:Type*} (l:Filter ι) [NeBot l]
    (R Q:ι→H→L[ℂ]H) (T B:H→L[ℂ]H) (k:H)
    (hR:ActualWeakOperatorConvergence l R T)
    (hDiff:Tendsto (fun j=>‖Q j-R j‖) l (𝓝 0))
    (hm:actualPair (T k) k≠0)
    (hSchur:∀ j f,B.adjoint (R j (B f))=Q j f+
      (actualPair (R j k) k)⁻¹ • actualRankOne (B.adjoint (R j k)) (B.adjoint ((R j).adjoint k)) f)
    (f g:H):
    actualPair (T (B f)) (B g)=actualPair (T f) g+
      actualPair (T (B f)) k*actualPair (T k) (B g)/(actualPair (T k) k) := by
  have hQ:=actual_weak_operator_small_norm_perturbation l R Q T hR hDiff
  have hTerm: Tendsto (fun j=>actualPair (Q j f) g+
      actualPair (R j (B f)) k*actualPair (R j k) (B g)/(actualPair (R j k) k)) l
      (𝓝 (actualPair (T f) g+
        actualPair (T (B f)) k*actualPair (T k) (B g)/(actualPair (T k) k))) :=
    (hQ f g).add (((hR (B f) k).mul (hR k (B g))).div (hR k k) hm)
  have hL:=hR (B f) (B g)
  have hEq j:=actual_schur_scalar_pair (R j) (Q j) B k f g (hSchur j f)
  exact tendsto_nhds_unique (hL.congr' (Filter.Eventually.of_forall hEq)) hTerm

#print axioms BOActual.actual_resolvent_perturbation_identity
#print axioms BOActual.actual_resolvent_perturbation_norm
#print axioms BOActual.actual_weak_operator_small_norm_perturbation
#print axioms BOActual.actual_schur_scalar_pair
#print axioms BOActual.actual_weak_compression_limit
end BOActual
