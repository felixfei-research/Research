import VacancyPlane
noncomputable section
open scoped ENNReal InnerProductSpace
namespace WannierVacuum
open Classical

abbrev Site := ℤ × ℤ
abbrev Plane (m : ℕ) := lp (fun _ : Site=>EuclideanSpace ℂ (Fin m)) 2
abbrev Center := ℝ × ℝ

def planeDist (x : Site) (c : Center) : ℝ :=
  max |(x.1:ℝ)-c.1| |(x.2:ℝ)-c.2|

def stackDist (j : ℤ) (x : Site) (c : ℝ × Center) : ℝ :=
  max |(j:ℝ)-c.1| (planeDist x c.2)

def pointwiseExp2 {m : ℕ} {ι : Type*} (u : ι→Plane m) : Prop :=
  ∃ a C : ℝ, 0<a ∧ 0≤C ∧ ∃ c : ι→Center,
    ∀ i x, ‖u i x‖≤ C*Real.exp (-a*planeDist x (c i))

def columnExp3 {m : ℕ} {ι : Type*} (u : ι→Layers (Plane m)) : Prop :=
  ∃ a C : ℝ, 0<a ∧ 0≤C ∧ ∃ c : ι→ℝ × Center,
    ∀ i, (∀ j, Summable (fun x : Site=>
      Real.exp (2*a*stackDist j x (c i))*‖u i j x‖^2)) ∧
      Summable (fun j : ℤ=>∑' x : Site,Real.exp (2*a*stackDist j x (c i))*‖u i j x‖^2) ∧
      (∑' j : ℤ,∑' x : Site,Real.exp (2*a*stackDist j x (c i))*‖u i j x‖^2)≤C

theorem actual_projected_centres_localized {m : ℕ} {ι : Type*} {u : ι→Layers (Plane m)}
    (h : columnExp3 u) :
    pointwiseExp2 (fun i=>u i 0) := by
  obtain ⟨a,C,ha,hC,c,hc⟩ := h
  refine ⟨a,Real.sqrt C,ha,Real.sqrt_nonneg _,fun i=>(c i).2,?_⟩
  intro i x
  let f (j : ℤ) (y : Site) := Real.exp (2*a*stackDist j y (c i))*‖u i j y‖^2
  have hf (j : ℤ) (y : Site) : 0≤f j y := by unfold f; positivity
  have h1 : f 0 x ≤ ∑' y,f 0 y :=
    (hc i).1 0 |>.le_tsum x (fun y _=>hf 0 y)
  have h2 : (∑' y,f 0 y) ≤ ∑' j,∑' y,f j y :=
    (hc i).2.1.le_tsum 0 (fun j _=>tsum_nonneg (hf j))
  have hp : f 0 x≤C := h1.trans (h2.trans (hc i).2.2)
  have hm : planeDist x (c i).2≤stackDist 0 x (c i) := le_max_right _ _
  have he : Real.exp (2*a*planeDist x (c i).2)≤Real.exp (2*a*stackDist 0 x (c i)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity))
  have h3 : Real.exp (2*a*planeDist x (c i).2)*‖u i 0 x‖^2≤C :=
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hp
  have h4 : (Real.exp (a*planeDist x (c i).2)*‖u i 0 x‖)^2≤(Real.sqrt C)^2 := by
    rw [Real.sq_sqrt hC,mul_pow,←Real.exp_nat_mul]
    convert h3 using 2 <;> push_cast <;> ring
  have h5 := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg C)).mp h4
  rw [mul_comm] at h5
  apply (le_div_iff₀ (Real.exp_pos (a*planeDist x (c i).2))).2 at h5
  convert h5 using 1
  rw [show -a * planeDist x (c i).2 = -(a*planeDist x (c i).2) by ring,Real.exp_neg,div_eq_mul_inv]
  <;> ring

def planarBlock {m : ℕ} (P : Plane m→L[ℂ]Plane m) (x y : Site)
    (v : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  P (lp.single 2 y v) x

def stackBlock {m : ℕ} (A : Layers (Plane m)→L[ℂ]Layers (Plane m))
    (j k : ℤ) (x y : Site) (v : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  A (lp.single 2 k (lp.single 2 y v)) j x

theorem actual_stack_exponential_blocks {m : ℕ} (P : Plane m→L[ℂ]Plane m) (hP : ‖P‖≤1)
    {a C : ℝ} (hC : 0≤C)
    (h : ∀ x y v, ‖planarBlock P x y v‖≤C*Real.exp (-a*planeDist x (y.1,y.2))*‖v‖)
    (S : Set ℤ) (j k : ℤ) (x y : Site) (v : EuclideanSpace ℂ (Fin m)) :
    ‖stackBlock (stackOp P hP S) j k x y v‖≤C*Real.exp (-a*stackDist j x (k,(y.1,y.2)))*‖v‖ := by
  unfold stackBlock
  rw [stackOp_apply]
  by_cases hj : j=k
  · subst k
    by_cases hs : j∈S
    · simp only [hs,if_true]
      rw [show (lp.single 2 j (lp.single 2 y v) : Layers (Plane m)) j=lp.single 2 y v by simp]
      have hD : stackDist j x (j,(y.1,y.2))=planeDist x (y.1,y.2) := by
        simp [stackDist,planeDist,max_eq_right (le_max_of_le_left (abs_nonneg _))]
      rw [hD]
      exact h x y v
    · simp [hs]; positivity
  · by_cases hs : j∈S
    · simp [hs,lp.single_apply_ne,hj]; positivity
    · simp [hs]; positivity

end WannierVacuum
