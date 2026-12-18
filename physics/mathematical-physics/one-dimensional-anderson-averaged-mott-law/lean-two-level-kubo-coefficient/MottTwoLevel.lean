import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
namespace MottCoefficient

noncomputable def gap (a b τ : ℝ) := Real.sqrt ((a-b)^2+4*τ^2)
noncomputable def upper (a b τ : ℝ) := (a+b+gap a b τ)/2
noncomputable def lower (a b τ : ℝ) := (a+b-gap a b τ)/2
def act (a b τ : ℝ) (v : ℝ×ℝ) : ℝ×ℝ := (a*v.1+τ*v.2,τ*v.1+b*v.2)
def scale (x : ℝ) (v : ℝ×ℝ) : ℝ×ℝ := (x*v.1,x*v.2)
def normSq (v : ℝ×ℝ) : ℝ := v.1^2+v.2^2
def dot (v w : ℝ×ℝ) : ℝ := v.1*w.1+v.2*w.2

theorem gap_sq (a b τ : ℝ) : (gap a b τ)^2=(a-b)^2+4*τ^2 :=
  Real.sq_sqrt (by positivity)

theorem gap_pos {a b τ : ℝ} (hτ : 0<τ) : 0<gap a b τ :=
  Real.sqrt_pos.mpr (by positivity)

theorem upper_coordinate_pos {a b τ : ℝ} (hτ : 0<τ) : 0<upper a b τ-a := by
  unfold upper
  have hg := gap_pos (a:=a) (b:=b) hτ
  by_contra h
  have hh : gap a b τ ≤ a-b := by linarith
  have hhh := pow_le_pow_left₀ hg.le hh 2
  rw [gap_sq] at hhh
  nlinarith [sq_pos_of_pos hτ]

noncomputable def upperVector (a b τ : ℝ) : ℝ×ℝ :=
  let u:=upper a b τ-a
  let c:=Real.sqrt (τ^2+u^2)
  (τ/c,u/c)

noncomputable def lowerVector (a b τ : ℝ) : ℝ×ℝ :=
  let u:=upper a b τ-a
  let c:=Real.sqrt (τ^2+u^2)
  (-u/c,τ/c)

theorem normalized_two_level {a b τ : ℝ} (hτ : 0<τ) :
    let x:=upper a b τ
    let y:=lower a b τ
    let p:=upperVector a b τ
    let q:=lowerVector a b τ
    y<x ∧ normSq p=1 ∧ normSq q=1 ∧ dot p q=0 ∧
      act a b τ p=scale x p ∧ act a b τ q=scale y q ∧
      (p.1*p.2)^2=τ^2/(x-y)^2 := by
  dsimp only
  let x := upper a b τ
  let y := lower a b τ
  let u := x-a
  let c := Real.sqrt (τ^2+u^2)
  have hu : 0<u := upper_coordinate_pos hτ
  have hc : 0<c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c^2=τ^2+u^2 := Real.sq_sqrt (by positivity)
  have hD : x-y=gap a b τ := by dsimp [x,y,upper,lower]; ring
  have hxy : x+y=a+b := by dsimp [x,y,upper,lower]; ring
  have hDet : (x-a)*(x-b)=τ^2 := by
    dsimp [x,upper]
    nlinarith [gap_sq a b τ]
  have hNg : c^2=u*(x-y) := by
    rw [hc2]
    dsimp [u]
    nlinarith
  change y<x ∧ normSq (τ/c,u/c)=1 ∧ normSq (-u/c,τ/c)=1 ∧
    dot (τ/c,u/c) (-u/c,τ/c)=0 ∧
    act a b τ (τ/c,u/c)=scale x (τ/c,u/c) ∧
    act a b τ (-u/c,τ/c)=scale y (-u/c,τ/c) ∧
    ((τ/c)*(u/c))^2=τ^2/(x-y)^2
  have hyx : y<x := sub_pos.mp (hD ▸ gap_pos hτ)
  refine ⟨hyx,?_,?_,?_,?_,?_,?_⟩
  · unfold normSq; rw [div_pow,div_pow,←add_div,hc2]; apply div_self; positivity
  · unfold normSq; rw [div_pow,div_pow,neg_sq,←add_div,hc2,add_comm (u^2)]; apply div_self; positivity
  · unfold dot; ring
  · unfold act scale
    apply Prod.ext <;> dsimp only <;> field_simp [hc.ne'] <;> dsimp [u] <;> nlinarith
  · unfold act scale
    apply Prod.ext <;> dsimp only <;> field_simp [hc.ne'] <;> dsimp [u] <;> nlinarith
  · have hmul : (τ/c)*(u/c)=τ/(x-y) := by
      calc
        _ = τ*u/c^2 := by ring
        _ = _ := by rw [hNg]; field_simp [hu.ne',(sub_pos.mpr hyx).ne']
    rw [hmul,div_pow]

/-- Normalized lifted mixing, current factor and the two diagonal Jacobian slopes. -/
theorem lifted_current_cancellation {a b τ A B : ℝ} (hτ : 0<τ) (hA : 0<A) (hB : 0<B) :
    let p:=upperVector a b τ
    let q:=lowerVector a b τ
    let Δ:=upper a b τ-lower a b τ;
    -((p.1/Real.sqrt A)*(q.1/Real.sqrt A)*(p.2/Real.sqrt B)*(q.2/Real.sqrt B)) *
      Δ^2 * (A*B) = τ^2 := by
  let p := upperVector a b τ
  let q := lowerVector a b τ
  let Δ := upper a b τ-lower a b τ
  have hi := normalized_two_level (a:=a) (b:=b) hτ
  have hΔ : 0<Δ := sub_pos.mpr hi.1
  have hp : (p.1*p.2)^2=τ^2/Δ^2 := hi.2.2.2.2.2.2
  have h1 : q.1= -p.2 := by simp [q,p,lowerVector,upperVector] <;> ring
  have h2 : q.2=p.1 := rfl
  dsimp only
  change -((p.1/Real.sqrt A)*(q.1/Real.sqrt A)*(p.2/Real.sqrt B)*(q.2/Real.sqrt B))*Δ^2*(A*B)=_
  rw [h1,h2]
  calc
    _ = (p.1*p.2)^2*Δ^2 := by
      have hsa := Real.sq_sqrt hA.le
      have hsb := Real.sq_sqrt hB.le
      calc
        _ = ((p.1*p.2)^2*Δ^2*(A*B))/((Real.sqrt A)^2*(Real.sqrt B)^2) := by ring
        _ = _ := by rw [hsa,hsb,mul_div_cancel_right₀ _ (by positivity : A*B≠0)]
    _ = _ := by rw [hp]; exact div_mul_cancel₀ _ (pow_ne_zero _ hΔ.ne')

end MottCoefficient
