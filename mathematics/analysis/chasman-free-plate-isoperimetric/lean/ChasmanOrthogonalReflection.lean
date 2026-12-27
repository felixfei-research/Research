import ChasmanActualHaarEigen

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1400000

def plateOuter {d:ℕ}(v:Fin d→ℝ):Matrix (Fin d) (Fin d) ℝ:=fun i j=>v i*v j

lemma plate_outer_transpose {d:ℕ}(v:Fin d→ℝ):(plateOuter v)ᵀ=plateOuter v:=by
  ext i j;unfold plateOuter;simp [mul_comm]

lemma plate_outer_square {d:ℕ}(v:Fin d→ℝ):
    plateOuter v*plateOuter v=(v⬝ᵥv)•plateOuter v:=by
  ext i j
  simp only [Matrix.mul_apply,plateOuter,Matrix.smul_apply,smul_eq_mul,dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma plate_outer_mulVec {d:ℕ}(v x:Fin d→ℝ):
    plateOuter v*ᵥx=(v⬝ᵥx)•v:=by
  ext i
  simp only [Matrix.mulVec,dotProduct,plateOuter,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

def plateReflectionMatrix {d:ℕ}(v:Fin d→ℝ):Matrix (Fin d) (Fin d) ℝ:=
  1-(2/(v⬝ᵥv))•plateOuter v

lemma plate_reflection_transpose {d:ℕ}(v:Fin d→ℝ):
    (plateReflectionMatrix v)ᵀ=plateReflectionMatrix v:=by
  unfold plateReflectionMatrix
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,plate_outer_transpose]

lemma plate_reflection_square {d:ℕ}(v:Fin d→ℝ)(hv:v⬝ᵥv≠0):
    plateReflectionMatrix v*plateReflectionMatrix v=1:=by
  let a:=2/(v⬝ᵥv)
  let P:=plateOuter v
  have hP:P*P=(v⬝ᵥv)•P:=plate_outer_square v
  change (1-a•P)*(1-a•P)=1
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,hP,smul_smul,smul_smul]
  have ha:a*a*(v⬝ᵥv)=2*a:=by dsimp [a];field_simp [hv]
  rw [ha,two_mul,add_smul]
  abel

def plateReflection {d:ℕ}(v:Fin d→ℝ)(hv:v⬝ᵥv≠0):PlateOG d:=
  ⟨plateReflectionMatrix v,(Matrix.mem_orthogonalGroup_iff _ _).mpr (by rw [plate_reflection_transpose,plate_reflection_square v hv])⟩

lemma plate_reflection_apply {d:ℕ}(v x:Fin d→ℝ)(hv:v⬝ᵥv≠0):
    plateOrthoEquiv (plateReflection v hv) x=x-(2*(v⬝ᵥx)/(v⬝ᵥv))•v:=by
  change (1-(2/(v⬝ᵥv))•plateOuter v)*ᵥx=_
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,plate_outer_mulVec,smul_smul]
  congr 2
  ring

/-- Actual orthogonal transitivity on every Euclidean sphere, including
radius zero. Explicit Householder reflection, not a postulated action. -/
theorem plate_ortho_sphere_transitive {d:ℕ}(x y:Fin d→ℝ)(h:actualRadius x=actualRadius y):
    ∃R:PlateOG d,plateOrthoEquiv R x=y:=by
  by_cases hxy:x=y
  · subst y;refine ⟨1,?_⟩;change (1:Matrix (Fin d) (Fin d) ℝ)*ᵥx=x;exact Matrix.one_mulVec _
  let v:=x-y
  have hv0:v≠0:=by intro hv;exact hxy (sub_eq_zero.mp hv)
  have hvpre:0<v⬝ᵥv:=by
    rw [dotProduct];simp_rw [←pow_two]
    obtain ⟨j,hj⟩:∃j,v j≠0:=by
      by_contra! hz;exact hv0 (funext hz)
    exact (sq_pos_of_ne_zero hj).trans_le (Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ j))
  have H:x⬝ᵥx=y⬝ᵥy:=by
    simp only [dotProduct,←pow_two,←actual_radius_sq,h]
  have hD:v⬝ᵥv=2*(v⬝ᵥx):=by
    dsimp [v]
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,sub_dotProduct]
    rw [dotProduct_comm x y]
    linarith only [H]
  refine ⟨plateReflection v hvpre.ne',?_⟩
  have hc:2*(v⬝ᵥx) / (v⬝ᵥv)=1:=by rw [←hD,div_self hvpre.ne']
  rw [plate_reflection_apply,hc,one_smul]
  simp [v]

#print axioms plate_reflection_apply
#print axioms plate_ortho_sphere_transitive
end
end ChasmanFreePlate
