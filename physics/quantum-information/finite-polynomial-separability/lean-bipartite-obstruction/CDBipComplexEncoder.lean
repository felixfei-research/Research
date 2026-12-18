import CDBipAffineProduct
import CDBipQubit

open scoped BigOperators
noncomputable section
namespace CDBipartite

abbrev C25 := Fin 25→ℂ

def pairC (a : C25) (m : V25) : ℂ := ∑ i, a i * (m i:ℂ)

def pairCLin (m : V25) : C25→ₗ[ℂ] ℂ where
  toFun := fun a=>pairC a m
  map_add' := by intro a b; simp [pairC,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    simp only [pairC,Pi.smul_apply,smul_eq_mul,RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def formVecC (A B C D : Fin 4→ℂ) : C25 :=
  ∑ a, ∑ b, ∑ c, ∑ d, (A a * B b * C c * D d) • fun i=>
    (lookup (exponent 1 a b c d) (exponent 2 a b c d) (exponent 3 a b c d) i : ℂ)

theorem formPairC (A B C D : Fin 4→ℂ) (x y z : ℝ) (h : SphereQuartic x y z) :
    pairC (formVecC A B C D) (feat x y z)=
      (∑ a, A a*(affineAxes x y z a:ℂ))*(∑ b, B b*(affineAxes x y z b:ℂ))*
      (∑ c, C c*(affineAxes x y z c:ℂ))*(∑ d, D d*(affineAxes x y z d:ℂ)) := by
  change pairCLin (feat x y z) (formVecC A B C D)=_
  simp only [formVecC,map_sum,map_smul,smul_eq_mul]
  have hf (a b c d : Fin 4) :
      pairCLin (feat x y z) (fun i =>
        (lookup (exponent 1 a b c d) (exponent 2 a b c d) (exponent 3 a b c d) i:ℂ)) =
        ((affineAxes x y z a*affineAxes x y z b*affineAxes x y z c*affineAxes x y z d:ℝ):ℂ) := by
    have hr := lookup_eq _ _ _ (exp_count a b c d) x y z h
    rw [←axes_product a b c d x y z] at hr
    have hf := congrArg ((↑) : ℝ→ℂ) hr
    unfold pair25 at hf
    simpa [pairCLin,pairC] using hf
  simp_rw [hf]
  push_cast
  let F := fun i => A i*(affineAxes x y z i:ℂ)
  let G := fun i => B i*(affineAxes x y z i:ℂ)
  let J := fun i => C i*(affineAxes x y z i:ℂ)
  let K := fun i => D i*(affineAxes x y z i:ℂ)
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F a*G b*J c*K d := by
      congr 1
      ext a
      congr 1
      ext b
      congr 1
      ext c
      congr 1
      ext d
      simp only [F,G,J,K]
      ring
    _ = _ := by
      change _= (∑ a,F a)*(∑ b,G b)*(∑ c,J c)*(∑ d,K d)
      simp_rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,
        ←Finset.mul_sum,←Finset.sum_mul]

def qubitAffine (a b : Bool) : Fin 4→ℂ :=
  match a,b with
  | false,false => ![1/2,0,0,1/(2*(rad:ℂ))]
  | true,true => ![1/2,0,0,-1/(2*(rad:ℂ))]
  | true,false => ![0,1/(2*(rad:ℂ)),Complex.I/(2*(rad:ℂ)),0]
  | false,true => ![0,1/(2*(rad:ℂ)),-Complex.I/(2*(rad:ℂ)),0]

def spinor (x y z : ℝ) : Bool→ℂ := fun b=>if b then spinB x y z else spinA z

theorem qubitAffine_eval (a b : Bool) (x y z : ℝ) (h : SphereQuartic x y z) :
    (∑ j, qubitAffine a b j*(affineAxes x y z j:ℂ)) =
      spinor x y z a * star (spinor x y z b) := by
  obtain ⟨hA,hB,hC⟩ := bloch_spinor x y z h
  have hA' : spinA z * star (spinA z) = (blochA z:ℂ) := by rw [←hA]; exact Complex.mul_conj _
  have hB' : spinB x y z * star (spinB x y z) = (blochB z:ℂ) := by rw [←hB]; exact Complex.mul_conj _
  have hC' : spinA z * star (spinB x y z) = star (blochC x y) := by
    rw [←hC,star_mul,star_star]
  have hr : (rad:ℂ)≠0 := by exact_mod_cast rad_pos.ne'
  cases a <;> cases b
  · change _ = spinA z * star (spinA z)
    rw [hA']
    simp [qubitAffine,affineAxes,Fin.sum_univ_succ,blochA]
    push_cast
    field_simp
  · change _ = spinA z * star (spinB x y z)
    rw [hC']
    simp [qubitAffine,affineAxes,Fin.sum_univ_succ,blochC,Complex.star_def]
    field_simp
  · change _ = spinB x y z * star (spinA z)
    rw [hC]
    simp [qubitAffine,affineAxes,Fin.sum_univ_succ,blochC]
    field_simp
  · change _ = spinB x y z * star (spinB x y z)
    rw [hB']
    simp [qubitAffine,affineAxes,Fin.sum_univ_succ,blochB]
    push_cast
    field_simp
    ring

#print axioms qubitAffine_eval
end CDBipartite
