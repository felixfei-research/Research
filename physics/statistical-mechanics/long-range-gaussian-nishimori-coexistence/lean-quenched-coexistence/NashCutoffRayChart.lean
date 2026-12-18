import NashCutoffChart
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma shifted_radius {n : ℕ} (e : LineEdge) (t : ℤ)
    (h₁ : 0 ≤ e.val.1+t ∧ e.val.1+t<n) (h₂ : 0 ≤ e.val.2+t ∧ e.val.2+t<n) :
    (incidentRadius (internalizedEdge e t h₁ h₂):ℤ) = e.val.2 - e.val.1 - 1 := by
  have L := e.property
  unfold incidentRadius internalizedEdge internalSite
  dsimp only
  omega

def localPositiveRay {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i+(j.val:ℤ)+1+t ∧ i+(j.val:ℤ)+1+t<n)
    (j : Fin R) : LocalEdge n :=
  internalizedEdge (positiveRay i j.val) t hi (hr j)

@[simp] lemma localPositiveRay_radius {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i+(j.val:ℤ)+1+t ∧ i+(j.val:ℤ)+1+t<n)
    (j : Fin R) : incidentRadius (localPositiveRay i t R hi hr j) = j.val := by
  unfold localPositiveRay
  have H := shifted_radius (positiveRay i j.val) t hi (hr j)
  change (_ : ℤ) = i+(j.val:ℤ)+1-i-1 at H
  omega

def localNegativeRay {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i-(j.val:ℤ)-1+t ∧ i-(j.val:ℤ)-1+t<n)
    (j : Fin R) : LocalEdge n :=
  internalizedEdge (negativeRay i j.val) t (hr j) hi

@[simp] lemma localNegativeRay_radius {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i-(j.val:ℤ)-1+t ∧ i-(j.val:ℤ)-1+t<n)
    (j : Fin R) : incidentRadius (localNegativeRay i t R hi hr j) = j.val := by
  unfold localNegativeRay
  have H := shifted_radius (negativeRay i j.val) t (hr j) hi
  change (_ : ℤ) = i-(i-(j.val:ℤ)-1)-1 at H
  omega

def localPositiveRayEquiv {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i+(j.val:ℤ)+1+t ∧ i+(j.val:ℤ)+1+t<n) :
    Fin R ≃ {e : LocalEdge n // e.val.1=internalSite (i+t) hi ∧ incidentRadius e<R} where
  toFun j := ⟨localPositiveRay i t R hi hr j,rfl,by simpa using j.isLt⟩
  invFun e := ⟨incidentRadius e.val,e.property.2⟩
  left_inv j := Fin.ext (localPositiveRay_radius i t R hi hr j)
  right_inv e := Subtype.ext (incident_radius_inj_left (internalSite (i+t) hi)
    rfl e.property.1 (localPositiveRay_radius i t R hi hr _))

def localNegativeRayEquiv {n : ℕ} (i t : ℤ) (R : ℕ)
    (hi : 0 ≤ i+t ∧ i+t<n)
    (hr : ∀ j : Fin R, 0 ≤ i-(j.val:ℤ)-1+t ∧ i-(j.val:ℤ)-1+t<n) :
    Fin R ≃ {e : LocalEdge n // e.val.2=internalSite (i+t) hi ∧ incidentRadius e<R} where
  toFun j := ⟨localNegativeRay i t R hi hr j,rfl,by simpa using j.isLt⟩
  invFun e := ⟨incidentRadius e.val,e.property.2⟩
  left_inv j := Fin.ext (localNegativeRay_radius i t R hi hr j)
  right_inv e := Subtype.ext (incident_radius_inj_right (internalSite (i+t) hi)
    rfl e.property.1 (localNegativeRay_radius i t R hi hr _))

end NishimoriCoexistence
