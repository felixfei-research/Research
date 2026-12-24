import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Exact rank-one Schur inversion for the unbounded-domain
regulators in the periodic Benjamin–Ono resolvent argument.
The bounded resolvent maps into the actual common linear domain.
The lower diagonal inverse is applied only on that domain.
All rows are genuine Hilbert adjoint pairings. -/
set_option maxHeartbeats 2000000
noncomputable section
open ContinuousLinearMap
open scoped ComplexConjugate
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualPair (x y:H):ℂ:=inner ℂ y x

def actualRankOne (q w:H) (x:H):H:=actualPair x w • q

theorem actual_compression_resolvent_lower
    (D:Submodule ℂ H) (A:D→ₗ[ℂ]H) (z:ℂ)
    (k:D) (B:H→L[ℂ]H) (BD:D→ₗ[ℂ]D)
    (hBD:∀ y:D,(BD y:H)=B y)
    (hBk:B.adjoint k=0)
    (hDec:∀ y:D,∃ yD:D,(yD:H)=B.adjoint y ∧
      (y:H)=actualPair y k • (k:H)+B yD)
    (R Cinv:H→L[ℂ]H)
    (rdom:∀ x,R x∈D)
    (rEq:∀ x,A ⟨R x,rdom x⟩-z • R x=x)
    (cLeft:∀ y:D,Cinv (B.adjoint (A (BD y))-z • (y:H))=y)
    (hB:∀ x,B.adjoint (B x)=x)
    (x:H):
    B.adjoint (R x)=Cinv (B.adjoint x)-actualPair (R x) k • Cinv (B.adjoint (A k)) := by
  let y:D:=⟨R x,rdom x⟩
  obtain ⟨yD,hyD,hDecy⟩:=hDec y
  let a:=actualPair (R x) k
  have he:y=a • k+BD yD:=by
    apply Subtype.ext
    simpa only [y,a,hBD,Submodule.coe_add,Submodule.coe_smul] using hDecy
  have hr: B.adjoint (A y)-z • B.adjoint (R x)=B.adjoint x:=by
    have h:=congrArg B.adjoint (rEq x)
    simpa only [y,map_sub,map_smul] using h
  have hr':a • B.adjoint (A k)+(B.adjoint (A (BD yD))-z • (yD:H))=B.adjoint x:=by
    rw [he,map_add,map_smul,map_add,map_smul,←hyD] at hr
    rw [←hr]
    abel
  have hc:=congrArg Cinv hr'
  rw [map_add,map_smul,cLeft] at hc
  rw [←hyD,←hc]
  abel

theorem actual_compressed_resolvent_schur
    (D:Submodule ℂ H) (A:D→ₗ[ℂ]H) (z:ℂ)
    (k:D) (B:H→L[ℂ]H) (BD:D→ₗ[ℂ]D)
    (hBD:∀ y:D,(BD y:H)=B y)
    (hBk:B.adjoint k=0)
    (hDec:∀ y:D,∃ yD:D,(yD:H)=B.adjoint y ∧
      (y:H)=actualPair y k • (k:H)+B yD)
    (R Cinv:H→L[ℂ]H)
    (rdom:∀ x,R x∈D)
    (rEq:∀ x,A ⟨R x,rdom x⟩-z • R x=x)
    (cLeft:∀ y:D,Cinv (B.adjoint (A (BD y))-z • (y:H))=y)
    (hB:∀ x,B.adjoint (B x)=x)
    (hm:actualPair (R k) k≠0) (f:H):
    B.adjoint (R (B f))=Cinv f+
      (actualPair (R k) k)⁻¹ • actualRankOne (B.adjoint (R k)) (B.adjoint (R.adjoint k)) f := by
  let m:=actualPair (R k) k
  let q:=B.adjoint (R k)
  let h:=Cinv (B.adjoint (A k))
  have hq:q= -m • h:=by
    have he:=actual_compression_resolvent_lower D A z k B BD hBD hBk hDec R Cinv rdom rEq cLeft hB k
    simpa only [q,m,h,hBk,map_zero,zero_sub,neg_smul] using he
  have hRow:actualPair (R (B f)) k=actualPair f (B.adjoint (R.adjoint k)):=by
    unfold actualPair
    rw [B.adjoint_inner_left,R.adjoint_inner_left]
  have he:=actual_compression_resolvent_lower D A z k B BD hBD hBk hDec R Cinv rdom rEq cLeft hB (B f)
  rw [hB,hRow] at he
  change B.adjoint (R (B f))=Cinv f-actualPair f (B.adjoint (R.adjoint k)) • h at he
  rw [he]
  change Cinv f-actualPair f (B.adjoint (R.adjoint k)) • h=Cinv f+m⁻¹ •
    (actualPair f (B.adjoint (R.adjoint k)) • q)
  rw [hq,smul_smul,smul_smul]
  have hscalar:m⁻¹*actualPair f (B.adjoint (R.adjoint k))*(-m)=
    -actualPair f (B.adjoint (R.adjoint k)):=by
    field_simp [m,hm]
  rw [hscalar,neg_smul,sub_eq_add_neg]

#print axioms BOActual.actual_compression_resolvent_lower
#print axioms BOActual.actual_compressed_resolvent_schur
end BOActual
