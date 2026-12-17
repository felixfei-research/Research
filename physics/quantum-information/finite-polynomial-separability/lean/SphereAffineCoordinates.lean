import ReducedCoordinateCertificate

namespace ChenDokovic

structure ReducedSphereCoefficients where
  C : Fin 8 → ℝ
  L : Fin 7 → ℝ
  M : Fin 7 → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  deriving Inhabited

def sphereEval (j : ReducedSphereCoefficients) (x y z : ℝ) : ℝ :=
  cubicEval j.C x y z + q x*lowEval j.L x y z +
    q y*lowEval j.M x y z + j.a*(q x)^2+j.b*q x*q y+j.c*(q y)^2

theorem sphereEval_coefficients_injective
    (j k : ReducedSphereCoefficients)
    (h : ∀ x y z, x^2+y^2+z^2=3 → sphereEval j x y z = sphereEval k x y z) :
    j = k := by
  have hdiff (x y z : ℝ) (hs : x^2+y^2+z^2=3) :
      cubicEval (j.C-k.C) x y z + q x*lowEval (j.L-k.L) x y z +
        q y*lowEval (j.M-k.M) x y z + (j.a-k.a)*(q x)^2+
        (j.b-k.b)*q x*q y+(j.c-k.c)*(q y)^2 = 0 := by
    have hh := sub_eq_zero.mpr (h x y z hs)
    simp only [sphereEval,cubicEval,lowEval,multi8,multi7] at hh
    simp only [cubicEval,lowEval,multi8,multi7,Pi.sub_apply]
    linear_combination hh
  obtain ⟨hc,hl,hm,ha,hb,hc'⟩ := reduced_quartic_coordinates_unique
    (j.C-k.C) (j.L-k.L) (j.M-k.M) (j.a-k.a) (j.b-k.b) (j.c-k.c) hdiff
  cases j
  cases k
  simp only [ReducedSphereCoefficients.mk.injEq] at *
  exact ⟨sub_eq_zero.mp hc,sub_eq_zero.mp hl,sub_eq_zero.mp hm,
    sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc'⟩

theorem unique_reduced_coordinates {F : ℝ → ℝ → ℝ → ℝ} (hF : IsReduced F) :
    ∃! j : ReducedSphereCoefficients,
      ∀ x y z, x^2+y^2+z^2=3 → F x y z = sphereEval j x y z := by
  obtain ⟨C,L,M,a,b,c,h⟩ := hF
  refine ⟨⟨C,L,M,a,b,c⟩,h,?_⟩
  intro j hj
  apply sphereEval_coefficients_injective
  intro x y z hs
  exact (hj x y z hs).symm.trans (h x y z hs)

#print axioms unique_reduced_coordinates
end ChenDokovic
