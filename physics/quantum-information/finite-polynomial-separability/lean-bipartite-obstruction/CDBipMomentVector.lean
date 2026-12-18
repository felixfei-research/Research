import CDBipInjective
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace CDBipartite

abbrev V25 := Fin 25 → ℝ

def coeffOfVector (a : V25) : Coeff := ⟨⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6⟩,⟨a 7,a 8,a 9,a 10,a 11,a 12,a 13⟩,⟨a 14,a 15,a 16,a 17,a 18,a 19,a 20⟩,a 21,a 22,a 23,a 24⟩

def feat (x y z : ℝ) : V25 := ![1,x,y,z,x*y,x*z,y*z,q x*(1),q x*(x),q x*(y),q x*(z),q x*(x*y),q x*(x*z),q x*(y*z),q y*(1),q y*(x),q y*(y),q y*(z),q y*(x*y),q y*(x*z),q y*(y*z),q x^2,q x*q y,q y^2,H x y z]

def pair25 (a m : V25) : ℝ := ∑ i, a i*m i

theorem continuous_feat : Continuous (fun xyz : ℝ × ℝ × ℝ => feat xyz.1 xyz.2.1 xyz.2.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [feat,q,H] <;> fun_prop

theorem paired_is_actual (a : V25) (x y z : ℝ) :
    pair25 a (feat x y z)=(coeffOfVector a).val x y z := by
  simp [pair25,Fin.sum_univ_succ,feat,coeffOfVector,Coeff.val,Base.val]
  ring

theorem coeffOfVector_inj : Function.Injective coeffOfVector := by
  intro a b h
  ext i
  fin_cases i
  all_goals
    first
    | exact congrArg (fun p : Coeff => p.c.c) h
    | exact congrArg (fun p : Coeff => p.c.x) h
    | exact congrArg (fun p : Coeff => p.c.y) h
    | exact congrArg (fun p : Coeff => p.c.z) h
    | exact congrArg (fun p : Coeff => p.c.xy) h
    | exact congrArg (fun p : Coeff => p.c.xz) h
    | exact congrArg (fun p : Coeff => p.c.yz) h
    | exact congrArg (fun p : Coeff => p.b.c) h
    | exact congrArg (fun p : Coeff => p.b.x) h
    | exact congrArg (fun p : Coeff => p.b.y) h
    | exact congrArg (fun p : Coeff => p.b.z) h
    | exact congrArg (fun p : Coeff => p.b.xy) h
    | exact congrArg (fun p : Coeff => p.b.xz) h
    | exact congrArg (fun p : Coeff => p.b.yz) h
    | exact congrArg (fun p : Coeff => p.e.c) h
    | exact congrArg (fun p : Coeff => p.e.x) h
    | exact congrArg (fun p : Coeff => p.e.y) h
    | exact congrArg (fun p : Coeff => p.e.z) h
    | exact congrArg (fun p : Coeff => p.e.xy) h
    | exact congrArg (fun p : Coeff => p.e.xz) h
    | exact congrArg (fun p : Coeff => p.e.yz) h
    | exact congrArg (fun p : Coeff => p.aa) h
    | exact congrArg (fun p : Coeff => p.ab) h
    | exact congrArg (fun p : Coeff => p.bb) h
    | exact congrArg (fun p : Coeff => p.d) h

theorem feat_total (a : V25) (ha : a ≠ 0) :
    ∃ x y z, SphereQuartic x y z ∧ pair25 a (feat x y z)≠0 := by
  by_contra! hh
  apply ha
  apply coeffOfVector_inj
  exact (coeffOfVector a).eq_zero_of_zero_on_sphere (fun x y z hs=>by
    rw [←paired_is_actual];exact hh x y z hs)

def pairLinear (a : V25) : V25 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := pair25 a
    map_add' := by intro m n; simp only [pair25,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r n
      simp only [pair25,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring }

end CDBipartite
