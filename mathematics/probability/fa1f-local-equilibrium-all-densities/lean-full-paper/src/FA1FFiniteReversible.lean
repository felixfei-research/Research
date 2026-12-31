import FA1FStroockVaropoulos
noncomputable section
open scoped BigOperators
namespace FA1FLine

def reversibleBilinear {X I : Type*} [Fintype X] [Fintype I]
    (e : I→X→ℝ) (T : I→X→X) (f g : X→ℝ) : ℝ :=
    (1/2)*∑ x,∑ i,e i x*(f (T i x)-f x)*(g (T i x)-g x)

theorem reversible_bilinear_ibp {X I : Type*} [Fintype X] [Fintype I]
    (e : I→X→ℝ) (T : I→X→X) (hT : ∀ i,Function.Involutive (T i))
    (he : ∀ i x,e i (T i x)=e i x) (f g : X→ℝ) :
    (∑ x,∑ i,e i x*f x*(g (T i x)-g x)) = -reversibleBilinear e T f g := by
  have E (i : I) : ∑ x,e i x*f x*(g (T i x)-g x) =
      ∑ x,e i x*f (T i x)*(g x-g (T i x)) := by
    let equiv := (hT i).toPerm (T i)
    exact Fintype.sum_equiv equiv _ _ (fun x=>by
      change e i x*f x*(g (T i x)-g x) = e i (T i x)*f (T i (T i x))*(g (T i x)-g (T i (T i x)))
      rw [he,hT])
  let L (x : X) (i : I) := e i x*f x*(g (T i x)-g x)
  let R (x : X) (i : I) := e i x*f (T i x)*(g x-g (T i x))
  have K : ∑ x,∑ i,L x i = ∑ x,∑ i,R x i := by
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=R)]
    exact Finset.sum_congr rfl (fun i _=>E i)
  have H : (∑ x,∑ i,L x i)+(∑ x,∑ i,R x i) =
     -(∑ x,∑ i,e i x*(f (T i x)-f x)*(g (T i x)-g x)) := by
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro i _
    dsimp [L,R];ring
  unfold reversibleBilinear
  dsimp [L,R] at K H
  linarith

theorem reversibleBilinear_power_bound {X I : Type*} [Fintype X] [Fintype I]
    (e : I→X→ℝ) (T : I→X→X) (he : ∀ i x,0≤e i x)
    (f : X→ℝ) (hf : ∀ x,0≤f x) {p : ℝ} (hp : 2≤p) :
    (4*(p-1)/p^2) * reversibleBilinear e T (fun x=>f x^(p/2)) (fun x=>f x^(p/2)) ≤
      reversibleBilinear e T (fun x=>f x^(p-1)) f := by
  have p0 : 0<p := by linarith
  have K (x : X) (i : I) :
      (4*(p-1)/p^2)*(e i x*(f (T i x)^(p/2)-f x^(p/2))*(f (T i x)^(p/2)-f x^(p/2))) ≤
          e i x*(f (T i x)^(p-1)-f x^(p-1))*(f (T i x)-f x) := by
    have H := stroock_varopoulos (hf (T i x)) (hf x) hp
    have H' := (div_le_iff₀ (sq_pos_of_ne_zero p0.ne')).mpr
      (show 4*(p-1)*(f (T i x)^(p/2)-f x^(p/2))^2 ≤
        ((f (T i x)-f x)*(f (T i x)^(p-1)-f x^(p-1)))*p^2 by linarith only [H])
    have E := mul_le_mul_of_nonneg_left H' (he i x)
    convert E using 1 <;> ring
  unfold reversibleBilinear
  rw [mul_left_comm (4*(p-1)/p^2),Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (K x i) (show 0≤(1/2:ℝ) by norm_num)

#print axioms reversible_bilinear_ibp
#print axioms reversibleBilinear_power_bound
end FA1FLine
