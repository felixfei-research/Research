import OseenActualAnsatzDerivatives
import Mathlib.Tactic.FunProp

open Real
noncomputable section
namespace OseenRecovery

structure Params where
  h : ℝ
  hp : ℝ
  a : ℝ
  ap : ℝ
  b : ℝ
  bp : ℝ
  ξ : ℝ
  cotθ : ℝ

def α (p : Params) := p.h*p.a*Real.cos p.ξ
def αt (p : Params) := p.h*p.ap*Real.cos p.ξ
def D (p : Params) := p.h^2*p.b*Real.sin (2*p.ξ)
def Dt (p : Params) := p.h^2*p.bp*Real.sin (2*p.ξ)
def B (p : Params) (ε : ℝ) := ε*D p
def Bt (p : Params) (ε : ℝ) := ε*Dt p
def Bθ (p : Params) (ε : ℝ) :=
  2*p.h^2*p.b*Real.cos (2*p.ξ)+ε*(2*p.h*p.hp*p.b*Real.sin (2*p.ξ))
def Bαθ (p : Params) (ε : ℝ) :=
  ε*D p*p.hp*p.a*Real.cos p.ξ - D p*p.h*p.a*Real.sin p.ξ
def R (p : Params) (ε : ℝ) := radialAmp (B p ε)
def A (p : Params) (ε : ℝ) := radialComp (B p ε) (α p)
def C (p : Params) (ε : ℝ) := azimuthComp (B p ε) (α p)
def Rt (p : Params) (ε : ℝ) := -B p ε * Bt p ε / R p ε
def BRθ (p : Params) (ε : ℝ) := -(B p ε)^2 * Bθ p ε / R p ε
def At (p : Params) (ε : ℝ) := Rt p ε*Real.cos (α p) - R p ε*Real.sin (α p)*αt p
def Ct (p : Params) (ε : ℝ) := Rt p ε*Real.sin (α p) + R p ε*Real.cos (α p)*αt p
def BAθ (p : Params) (ε : ℝ) := BRθ p ε*Real.cos (α p)-R p ε*Real.sin (α p)*Bαθ p ε
def BCθ (p : Params) (ε : ℝ) := BRθ p ε*Real.sin (α p)+R p ε*Real.cos (α p)*Bαθ p ε

-- The four exact spherical components in Eq. (2.1), after multiplying the
-- angular derivatives by B so that no singular 1/ε remains.
def splay (p : Params) (ε : ℝ) := 2*A p ε-At p ε+Bθ p ε+B p ε*p.cotθ
def bendR (p : Params) (ε : ℝ) := -A p ε*At p ε+BAθ p ε-(B p ε)^2-(C p ε)^2
def bendθ (p : Params) (ε : ℝ) := -A p ε*Bt p ε+B p ε*Bθ p ε+A p ε*B p ε-(C p ε)^2*p.cotθ
def bendφ (p : Params) (ε : ℝ) := -A p ε*Ct p ε+BCθ p ε+A p ε*C p ε+B p ε*C p ε*p.cotθ
def G (p : Params) := Real.sin (α p)-Real.cos (α p)*αt p-D p*p.h*p.a*Real.sin p.ξ
def leadingS (p : Params) := 2*Real.cos (α p)+Real.sin (α p)*αt p+2*p.h^2*p.b*Real.cos (2*p.ξ)
def excess (p : Params) (ε : ℝ) := (splay p ε)^2+8*((bendR p ε)^2+(bendθ p ε)^2+(bendφ p ε)^2)-4
def flatExcess (p : Params) := (leadingS p)^2+8*(G p)^2-4
def curvature (p : Params) := 8*(Real.sin (α p))^4*p.cotθ^2

theorem scaledAngularExact (p : Params) (N : ℝ) (hN : N ≠ 0) :
    B p N⁻¹ = p.h^2*p.b*Real.sin (2*p.ξ)/N ∧
    Bθ p N⁻¹ = 2*p.h^2*p.b*Real.cos (2*p.ξ)+2*p.h*p.hp*p.b*Real.sin (2*p.ξ)/N ∧
    Bαθ p N⁻¹ = B p N⁻¹ * (p.hp*p.a*Real.cos p.ξ-N*p.h*p.a*Real.sin p.ξ) ∧
    BAθ p N⁻¹ = B p N⁻¹ * ((-B p N⁻¹*Bθ p N⁻¹/R p N⁻¹)*Real.cos (α p)
                  -R p N⁻¹*Real.sin (α p)*(p.hp*p.a*Real.cos p.ξ-N*p.h*p.a*Real.sin p.ξ)) ∧
    BCθ p N⁻¹ = B p N⁻¹ * ((-B p N⁻¹*Bθ p N⁻¹/R p N⁻¹)*Real.sin (α p)
                  +R p N⁻¹*Real.cos (α p)*(p.hp*p.a*Real.cos p.ξ-N*p.h*p.a*Real.sin p.ξ)) := by
  have hscaled : Bαθ p N⁻¹ = B p N⁻¹ * (p.hp*p.a*Real.cos p.ξ-N*p.h*p.a*Real.sin p.ξ) := by
    unfold Bαθ B
    field_simp [hN]
    <;> ring
  refine ⟨?_, ?_, hscaled, ?_, ?_⟩
  · unfold B D; ring
  · unfold Bθ; ring
  · unfold BAθ BRθ; rw [hscaled]; ring
  · unfold BCθ BRθ; rw [hscaled]; ring

theorem leadingComponents (p : Params) :
    splay p 0 = leadingS p ∧
    bendR p 0 = -Real.sin (α p)*G p ∧
    bendθ p 0 = -(Real.sin (α p))^2*p.cotθ ∧
    bendφ p 0 = Real.cos (α p)*G p := by
  simp [splay, bendR, bendθ, bendφ, At, Ct, BAθ, BCθ, Rt, BRθ, Bθ, Bαθ, B, Bt,
    R, A, C, radialComp, azimuthComp, radialAmp, leadingS, G] <;> constructor <;> ring

theorem endpointExcess (p : Params) : excess p 0 = flatExcess p + curvature p := by
  obtain ⟨hs,hr,ht,hf⟩ := leadingComponents p
  unfold excess flatExcess curvature
  rw [hs,hr,ht,hf]
  calc
    _ = leadingS p^2 + 8 * (Real.sin (α p)^2+Real.cos (α p)^2) * G p^2
          +8*Real.sin (α p)^4*p.cotθ^2-4 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem physicalFiniteUnit (p : Params) (N : ℝ) (hN : 2 ≤ N)
    (hh : |p.h| ≤ 1) (hb : |p.b| ≤ 5/8) :
    A p N⁻¹ ^ 2 + B p N⁻¹ ^ 2 + C p N⁻¹ ^ 2 = 1 := by
  unfold A C
  apply ansatz_unit
  have hh2 : |p.h|^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hN0 : 0 < N := by linarith
  have hi : |N⁻¹| ≤ 1/2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hN0.le)]
    simpa [one_div] using (inv_le_inv₀ hN0 (by norm_num : (0:ℝ)<2)).2 hN
  have hD : |D p| ≤ 5/8 := by
    unfold D; rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ (1:ℝ)^2*(5/8)*1 := by gcongr; exact Real.abs_sin_le_one _
      _ = 5/8 := by norm_num
  unfold B; rw [abs_mul]
  calc
    _ ≤ (1/2)*(5/8) := mul_le_mul hi hD (abs_nonneg _) (by norm_num)
    _ < _ := by norm_num

#print axioms scaledAngularExact
#print axioms leadingComponents
#print axioms endpointExcess
#print axioms physicalFiniteUnit
end OseenRecovery
