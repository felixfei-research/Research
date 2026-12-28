import OseenActualPhysicalAnsatz
open Real Set
noncomputable section
namespace OseenRecovery

def αθRaw (p:Params) (N:ℝ) := p.hp*p.a*Real.cos p.ξ-N*p.h*p.a*Real.sin p.ξ
def RθRaw (p:Params) (N:ℝ) := -B p N⁻¹*Bθ p N⁻¹/R p N⁻¹
def AθRaw (p:Params) (N:ℝ) := RθRaw p N*Real.cos (α p)-R p N⁻¹*Real.sin (α p)*αθRaw p N
def CθRaw (p:Params) (N:ℝ) := RθRaw p N*Real.sin (α p)+R p N⁻¹*Real.cos (α p)*αθRaw p N

theorem actualPhysicalPolarDerivative (T γ l0 l r r0 N t θ φ:ℝ) (i:Fin 3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (ht:0<t) (h0:θ≠l0) (hl:θ≠l) (hr:θ≠r) (h4:θ≠r0) :
    HasDerivAt (fun x=>physicalField T γ l0 l r r0 N t x φ i)
      (let p:=physicalParams T γ l0 l r r0 N t θ
       frameComb θ φ (AθRaw p N-B p N⁻¹) (Bθ p N⁻¹+A p N⁻¹) (CθRaw p N) i) θ := by
  let p := fun x=>physicalParams T γ l0 l r r0 N t x
  have hn : N≠0 := by linarith
  have hhd := taper_derivative l0 l r r0 θ h1 h2 h3 h0 hl hr h4
  obtain ⟨hα,hB⟩ := polarProfileDerivative (a:=scheduleA T t) (b:=scheduleB T γ t) (N:=N) (θ0:=Real.pi/2) hhd hn
  have hα' : HasDerivAt (fun x=>α (p x)) (αθRaw (p θ) N) θ := hα
  have hB' : HasDerivAt (fun x=>B (p x) N⁻¹) (Bθ (p θ) N⁻¹) θ := by
    convert hB using 1
    · funext x; unfold p physicalParams polarParams B D; dsimp; ring
    · unfold p physicalParams polarParams Bθ; dsimp; ring
  have hlt := B_lt_one_physical T γ l0 l r r0 N t θ hT hγ h1 h2 h3 hN ht
  obtain ⟨hA,hC⟩ := ansatz_derivatives hB' hα' hlt
  exact polarCombinationDerivative hA hB' hC i

theorem actualPhysicalAzimuthDerivative (T γ l0 l r r0 N t θ φ:ℝ) (i:Fin 3) :
    HasDerivAt (fun x=>physicalField T γ l0 l r r0 N t θ x i)
      (let p:=physicalParams T γ l0 l r r0 N t θ
       frameComb θ φ (-C p N⁻¹*Real.sin θ) (-C p N⁻¹*Real.cos θ)
       (A p N⁻¹*Real.sin θ+B p N⁻¹*Real.cos θ) i) φ :=
  azimuthCombinationDerivative _ _ _ θ φ i

theorem scaledPolarComponents (p : Params) (N:ℝ) (hN:N≠0) :
    B p N⁻¹*AθRaw p N=BAθ p N⁻¹ ∧ B p N⁻¹*CθRaw p N=BCθ p N⁻¹ := by
  obtain ⟨_,_,_,hA,hC⟩ := scaledAngularExact p N hN
  exact ⟨hA.symm,hC.symm⟩

def actualDivergenceFactor (p : Params) (N θ φ:ℝ) :=
    vdot (eR θ φ) (dr θ φ (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹)) +
    vdot (eθ θ φ) (dθ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) (AθRaw p N) (Bθ p N⁻¹) (CθRaw p N)) +
    vdot (eφ φ) (dφ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹))

def actualBendVector (p : Params) (N θ φ:ℝ) : Vec3 :=
  fun i=>A p N⁻¹*dr θ φ (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹) i +
    B p N⁻¹*dθ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) (AθRaw p N) (Bθ p N⁻¹) (CθRaw p N) i +
    C p N⁻¹*dφ θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹) i

theorem actualSphericalSplayBend (p : Params) (N θ φ:ℝ) (hN:N≠0)
    (hc:p.cotθ=Real.cos θ/Real.sin θ) :
    actualDivergenceFactor p N θ φ=splay p N⁻¹ ∧
    actualBendVector p N θ φ=frameComb θ φ (bendR p N⁻¹) (bendθ p N⁻¹) (bendφ p N⁻¹) := by
  constructor
  · unfold actualDivergenceFactor
    rw [sphericalDivergence]
    unfold splay
    rw [hc]
  · unfold actualBendVector
    rw [sphericalDirectionalDerivative]
    obtain ⟨ha,hc'⟩ := scaledPolarComponents p N hN
    unfold bendR bendθ bendφ
    rw [←ha,←hc',hc]
    all_goals try ring

theorem actualSphericalDensity (p : Params) (N θ φ:ℝ) (hN:N≠0)
    (hc:p.cotθ=Real.cos θ/Real.sin θ) :
    (actualDivergenceFactor p N θ φ)^2+8*vdot (actualBendVector p N θ φ) (actualBendVector p N θ φ)-4 = excess p N⁻¹ := by
  obtain ⟨hs,hv⟩ := actualSphericalSplayBend p N θ φ hN hc
  rw [hs,hv,frameComb_dots]
  unfold excess; ring

#print axioms actualPhysicalPolarDerivative
#print axioms actualPhysicalAzimuthDerivative
#print axioms actualSphericalDensity
end OseenRecovery
