import OseenActualCartesianEnergyLocal
open Real Set
noncomputable section
namespace OseenRecovery

def cartSplayBendExcess (T γ l0 l r r0 N:ℝ) (y:Vec3) : ℝ :=
  let J:=Jcart T γ l0 l r r0 N y
  let u:=cartField T γ l0 l r r0 N y
  (divcart J)^2+8*vdot (cross3 u (curl3 J)) (cross3 u (curl3 J))-4/(radius y)^2

theorem cartPointwiseEnergy (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) :
    (Real.exp (-(x 0)))^2*cartSplayBendExcess T γ l0 l r r0 N (chartMap x)=
      excess (physicalParams T γ l0 l r r0 N (x 0) (x 1)) N⁻¹ := by
  let t:=x 0
  let θ:=x 1
  let φ:=x 2
  let p:=physicalParams T γ l0 l r r0 N t θ
  let R:=Real.exp (-t)
  let L:=fderiv ℝ (cartField T γ l0 l r r0 N) (chartMap x)
  let J:=Jcart T γ l0 l r r0 N (chartMap x)
  let u:=cartField T γ l0 l r r0 N (chartMap x)
  have hR:0<R := Real.exp_pos _
  have hN0:N≠0 := by linarith
  obtain ⟨hDr,hDt,hDp⟩ := chartDirectionalRelations T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
  change L (R • eR θ φ) = dr θ φ (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹) at hDr
  change L (R • eθ θ φ) = dθ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) (AθRaw p N) (Bθ p N⁻¹) (CθRaw p N) at hDt
  change L (R • eφ φ) = dφ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) at hDp
  have hdiv : R*divcart J=actualDivergenceFactor p N θ φ := by
    have h := scaleFrameTrace θ φ R L
    rw [hDr,hDt,hDp] at h
    exact h.symm
  have hu : u=frameComb θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) :=
    cartFieldChart T γ l0 l r r0 N x hx.1
  have hb : L (R • u)=actualBendVector p N θ φ := by
    rw [hu,scaleFrameDirection,hDr,hDt,hDp]
    rfl
  have hunit : ∀ j:Fin 3,vdot u (fun i=>J i j)=0 := cartUnitDerivative T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
  have hcurl := unitCurlBendNorm u J hunit
  have hLv : matVec J u = L u := linearMatrix_apply L u
  have hnorm : vdot (actualBendVector p N θ φ) (actualBendVector p N θ φ) =
      R^2*vdot (cross3 u (curl3 J)) (cross3 u (curl3 J)) := by
    rw [←hb,hcurl,hLv,map_smul]
    unfold vdot; simp [Pi.smul_apply]; ring
  have hE := actualSphericalDensity p N θ φ hN0 rfl
  rw [←hdiv,hnorm] at hE
  change R^2*cartSplayBendExcess T γ l0 l r r0 N (chartMap x)=excess p N⁻¹
  unfold cartSplayBendExcess
  rw [radiusChart]
  change R^2*((divcart J)^2+8*vdot (cross3 u (curl3 J)) (cross3 u (curl3 J))-4/R^2) = _
  rw [←hE]
  field_simp [hR.ne']
  <;> ring

#print axioms cartPointwiseEnergy
end OseenRecovery
