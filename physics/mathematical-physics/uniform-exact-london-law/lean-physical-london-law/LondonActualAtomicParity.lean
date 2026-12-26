import LondonActualNeutralGalerkinFamily
import LondonActualNeutralRotationGraph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonAtomicReflection:LondonAtomicH1Graph μ→L[ℝ] LondonAtomicH1Graph μ:=
  londonAtomicRotateGraph μ (LinearIsometryEquiv.neg ℝ)

def londonAtomicParityProjection (odd:Bool):LondonAtomicH1Graph μ→L[ℝ] LondonAtomicH1Graph μ:=
  (1/2:ℝ)•(ContinuousLinearMap.id ℝ _+(if odd then (-1:ℝ) else 1)•londonAtomicReflection μ)

lemma london_atomic_reflect_ae (u:LondonAtomicH1Graph μ):
    (∀ᵐx:E ∂μ,(londonAtomicReflection μ u).1 x=u.1 (-x)) ∧
      (∀ᵐx:E ∂μ,(londonAtomicReflection μ u).2 x= -u.2 (-x)):=by
  have H:=london_atomic_rotate_graph_ae μ (LinearIsometryEquiv.neg ℝ) u
  exact H

lemma london_atomic_reflection_involution (u:LondonAtomicH1Graph μ):
    londonAtomicReflection μ (londonAtomicReflection μ u)=u:=by
  let A:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  let r:=londonAtomicReflection μ
  have H:=london_atomic_reflect_ae μ (r u)
  have H1:=london_atomic_reflect_ae μ u
  have hP:=london_orthogonal_haar_preserves μ A
  have h1:∀ᵐx:E ∂μ,(r u).1 (-x)=u.1 (-(-x)):=hP.quasiMeasurePreserving.ae H1.1
  have h2:∀ᵐx:E ∂μ,(r u).2 (-x)= -u.2 (-(-x)):=hP.quasiMeasurePreserving.ae H1.2
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [H.1,h1] with x hX hA
    rw [hX,hA,neg_neg]
  · filter_upwards [H.2,h2] with x hX hA
    rw [hX,hA,neg_neg,neg_neg]

lemma london_atomic_parity_projection_apply (odd:Bool)(u:LondonAtomicH1Graph μ):
    londonAtomicParityProjection μ odd u=(1/2:ℝ)•(u+(if odd then (-1:ℝ) else 1)•londonAtomicReflection μ u):=rfl

/-- Exact parity projectors in the physical closed graph, preserving
each local Dirichlet domain. The even and odd graphs are genuine
eigenspaces of coordinate inversion, not independent parity flags. -/
theorem actual_london_atomic_parity_split (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    let p:=londonAtomicParityProjection μ false u
    let q:=londonAtomicParityProjection μ true u
    p∈londonAtomicDirichlet μ ℓ ∧ q∈londonAtomicDirichlet μ ℓ ∧
      londonAtomicReflection μ p=p ∧ londonAtomicReflection μ q= -q ∧ p+q=u:=by
  intro p q
  let D:=londonAtomicDirichlet μ ℓ
  let r:=londonAtomicReflection μ
  have hr:r u∈D:=actual_london_neutral_dirichlet_rotation_domain μ (LinearIsometryEquiv.neg ℝ) ℓ u hu
  have hp:p=(1/2:ℝ)•(u+r u):=by simp [p,london_atomic_parity_projection_apply,r]
  have hq:q=(1/2:ℝ)•(u-r u):=by simp [q,london_atomic_parity_projection_apply,r,sub_eq_add_neg]
  refine ⟨hp ▸ D.smul_mem _ (D.add_mem hu hr),hq ▸ D.smul_mem _ (D.sub_mem hu hr),?_,?_,?_⟩
  · change r p=p
    rw [hp,map_smul,map_add,london_atomic_reflection_involution]
    rw [add_comm]
  · change r q= -q
    rw [hq,map_smul,map_sub,london_atomic_reflection_involution,←smul_neg,neg_sub]
  · rw [hp,hq,←smul_add,show u+r u+(u-r u)=(2:ℝ)•u by rw [two_smul];abel,smul_smul]
    norm_num

lemma london_atomic_reflection_mass (u v:LondonAtomicH1Graph μ):
    ⟪(londonAtomicReflection μ u).1,(londonAtomicReflection μ v).1⟫_ℝ=⟪u.1,v.1⟫_ℝ:=
  (londonAtomicRotateL2 μ (LinearIsometryEquiv.neg ℝ)).inner_map_map _ _

/-- Inversion-even and inversion-odd physical orbitals are mass and
local form orthogonal, including the true radial shell perturbation. -/
theorem actual_london_even_odd_form_orthogonal
    (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (hRad:∀x:E,W (-x)=W x)(u v:LondonAtomicH1Graph μ)
    (hu:londonAtomicReflection μ u=u)(hv:londonAtomicReflection μ v= -v):
    ⟪u.1,v.1⟫_ℝ=0 ∧ londonNeutralBilinear μ W hW hδ hB u v=0:=by
  let r:=londonAtomicReflection μ
  let B:=londonNeutralBilinear μ W hW hδ hB
  have hM:=london_atomic_reflection_mass μ u v
  rw [hu,hv] at hM
  change ⟪u.1,-v.1⟫_ℝ=⟪u.1,v.1⟫_ℝ at hM
  rw [inner_neg_right] at hM
  refine ⟨by linarith only [hM],?_⟩
  have H(w:LondonAtomicH1Graph μ):B (r w) (r w)=B w w:=by
    unfold B
    rw [london_neutral_bilinear_diag,london_neutral_bilinear_diag]
    unfold londonNeutralShellEnergy
    unfold r londonAtomicReflection
    rw [(actual_london_neutral_rotation_energy μ (LinearIsometryEquiv.neg ℝ) w).2,
      london_atomic_rotate_shell μ (LinearIsometryEquiv.neg ℝ) W hRad w]
  have hSum(x y:LondonAtomicH1Graph μ):B (x+y) (x+y)=B x x+2*B x y+B y y:=by
    unfold B
    rw [london_neutral_bilinear_add,london_neutral_bilinear_symm μ W hW hδ hB x (x+y),
      london_neutral_bilinear_add,london_neutral_bilinear_symm μ W hW hδ hB y (x+y),
      london_neutral_bilinear_add,london_neutral_bilinear_symm μ W hW hδ hB y x]
    ring
  have hInv:=H (u+v)
  rw [map_add,hSum,hSum,H u,H v] at hInv
  change B u u+2*B (r u) (r v)+B v v=B u u+2*B u v+B v v at hInv
  rw [show r u=u from hu,show r v= -v from hv] at hInv
  have hNeg:B u (-v)= -B u v:=by
    unfold B
    rw [london_neutral_bilinear_symm μ W hW hδ hB u (-v)]
    rw [←neg_one_smul ℝ v,london_neutral_bilinear_smul,london_neutral_bilinear_symm μ W hW hδ hB v u]
    ring
  rw [hNeg] at hInv
  linarith only [hInv]
#print axioms actual_london_atomic_parity_split
#print axioms actual_london_even_odd_form_orthogonal
end
end LondonLower
