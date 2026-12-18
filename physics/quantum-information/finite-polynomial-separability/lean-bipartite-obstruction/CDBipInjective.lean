import CDBipJets

noncomputable section
namespace CDBipartite

theorem Coeff.eq_zero_of_zero_on_sphere (p : Coeff)
    (hp : ∀ x y z, SphereQuartic x y z → p.val x y z=0) :
    p=(⟨⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff) := by
  have hN : p.nonnegative := fun x y z hs=>le_of_eq (hp x y z hs).symm
  have hm : p.meanSeven=0 := by
    unfold Coeff.meanSeven
    rw [hp (-1) 1 1 (by norm_num [SphereQuartic]),hp 1 (-1) 1 (by norm_num [SphereQuartic]),
      hp 1 1 (-1) (by norm_num [SphereQuartic]),hp (-1) (-1) 1 (by norm_num [SphereQuartic]),
      hp (-1) 1 (-1) (by norm_num [SphereQuartic]),hp 1 (-1) (-1) (by norm_num [SphereQuartic]),
      hp (-1) (-1) (-1) (by norm_num [SphereQuartic])]
    norm_num
  obtain ⟨hc,hb,he,_⟩ := p.supporting_face hN hm
  have hd : p.d=0 := by
    have h := hp 1 1 1 (by norm_num [SphereQuartic])
    norm_num [Coeff.val,hc,Base.val,q,H] at h
    linarith
  have hquad (a b : ℝ) (ha : 0≤1+a) (hb' : 0≤1+b) (hab : 0≤1-a-b) :
      p.aa*a^2+p.ab*a*b+p.bb*b^2=0 := by
    let x := Real.sqrt (1+a)
    let y := Real.sqrt (1+b)
    let z := Real.sqrt (1-a-b)
    have hx : x^2=1+a := Real.sq_sqrt ha
    have hy : y^2=1+b := Real.sq_sqrt hb'
    have hz : z^2=1-a-b := Real.sq_sqrt hab
    have hs : SphereQuartic x y z := by unfold SphereQuartic; rw [hx,hy,hz]; ring
    have h := hp x y z hs
    simpa [Coeff.val,hc,hb,he,Base.val,hd,q,hx,hy] using h
  have hA := hquad (1/4) 0 (by norm_num) (by norm_num) (by norm_num)
  have hB := hquad 0 (1/4) (by norm_num) (by norm_num) (by norm_num)
  have hAB := hquad (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
  have hAa : p.aa=0 := by norm_num at hA; linarith
  have hBb : p.bb=0 := by norm_num at hB; linarith
  have hAb : p.ab=0 := by norm_num [hAa,hBb] at hAB; linarith
  cases p
  simp_all

/-- Exact sphere reduction for the one missing multilinear monomial. -/
theorem H_sphere_expansion (x y z : ℝ) (h : SphereQuartic x y z) :
    H x y z = 2*(1+x)*(1+y)*(1+z)+ q x*(1+y)*(z-x)+q y*(1+x)*(z-y) := by
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    H x y z = 2*(1+x)*(1+y)*(1+z)+ q x*(1+y)*(z-x)+q y*(1+x)*(z-y) +
      (1+x)*(1+y)*(x^2+y^2+z^2-3) := by unfold H q; ring
    _ = _ := by rw [hh,mul_zero,add_zero]

#print axioms Coeff.eq_zero_of_zero_on_sphere
#print axioms H_sphere_expansion
end CDBipartite
