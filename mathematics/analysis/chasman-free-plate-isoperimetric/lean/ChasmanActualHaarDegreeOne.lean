import ChasmanActualHaarEntry

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

lemma plate_axis_dot {d:ℕ}(j:Fin d)(x:Fin d→ℝ):
    plateRadialAxis j 1⬝ᵥx=x j:=by
  unfold dotProduct plateRadialAxis
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma plate_axis_dot_self {d:ℕ}(j:Fin d):
    plateRadialAxis j 1⬝ᵥplateRadialAxis j 1=1:=by
  rw [plate_axis_dot];simp [plateRadialAxis]

lemma plate_axis_smul {d:ℕ}(j:Fin d)(r:ℝ):
    plateRadialAxis j r=r•plateRadialAxis j 1:=by
  ext k
  simp only [plateRadialAxis,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

lemma plate_haar_entry_axis_vanish {d:ℕ}(F:(Fin d→ℝ)→ℝ)(k i j:Fin d)(r:ℝ)
    (hne:j≠i)(hI:Integrable (plateSphereF F (plateRadialAxis i r)) (plateOGHaar d)):
    plateEntryAvg F k (plateRadialAxis i r) j=0:=by
  let v:=plateRadialAxis j 1
  have hv:v⬝ᵥv=1:=plate_axis_dot_self j
  let R:=plateReflection v (by rw [hv];norm_num)
  have hFix:plateOrthoEquiv R (plateRadialAxis i r)=plateRadialAxis i r:=by
    change plateOrthoEquiv (plateReflection v _) (plateRadialAxis i r)=_
    rw [plate_reflection_apply,hv]
    have hDot:v⬝ᵥplateRadialAxis i r=0:=by
      change plateRadialAxis j 1⬝ᵥplateRadialAxis i r=0
      rw [plate_axis_dot];simp [plateRadialAxis,hne]
    simp [hDot]
  have H:=plate_haar_entry_equivariant F k R (plateRadialAxis i r) hI
  rw [hFix] at H
  let A:=plateEntryAvg F k (plateRadialAxis i r)
  change A=plateOrthoEquiv (plateReflection v _) A at H
  rw [plate_reflection_apply,hv] at H
  have E:=congrFun H j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_one] at E
  have hDot:v⬝ᵥA=A j:=plate_axis_dot j A
  have hV:v j=1:=by simp [v,plateRadialAxis]
  rw [hDot,hV,mul_one] at E
  linarith

lemma plate_haar_entry_axis {d:ℕ}(F:(Fin d→ℝ)→ℝ)(k i:Fin d)(r:ℝ)
    (hI:Integrable (plateSphereF F (plateRadialAxis i r)) (plateOGHaar d)):
    plateEntryAvg F k (plateRadialAxis i r)=
      (plateEntryAvg F k (plateRadialAxis i r) i)•plateRadialAxis i 1:=by
  ext j
  by_cases he:j=i
  · subst j;simp [plateRadialAxis]
  · have H:=plate_haar_entry_axis_vanish F k i j r he hI
    simp [plateRadialAxis,he,H]

def plateDegreeOneProfile {d:ℕ}(F:(Fin d→ℝ)→ℝ)(i j:Fin d)(r:ℝ):ℝ:=
  (d:ℝ)*plateEntryAvg F j (plateRadialAxis i r) i

lemma plate_degree_one_profiles_meas {d:ℕ}{F:(Fin d→ℝ)→ℝ}(hF:Measurable F)(i j:Fin d):
    Measurable (plateDegreeOneProfile F i j):=by
  unfold plateDegreeOneProfile plateEntryAvg
  exact measurable_const.mul ((plate_haar_avgF_meas (plate_entry_meas i j) hF).comp (plate_axis_continuous i).measurable)

lemma plate_degree_one_entry_formula {d:ℕ}(F:(Fin d→ℝ)→ℝ)(i j k:Fin d)
    (x:Fin d→ℝ)(hx:0<actualRadius x)
    (hI:Integrable (plateSphereF F x) (plateOGHaar d)):
    plateEntryAvg F k x j=
      plateEntryAvg F k (plateRadialAxis i (actualRadius x)) i*(x j/actualRadius x):=by
  let r:=actualRadius x
  let a:=plateRadialAxis i r
  have hR:actualRadius x=actualRadius a:=(plate_axis_radius i r hx.le).symm
  obtain ⟨S,hS⟩:=plate_ortho_sphere_transitive x a hR
  have hSa:plateOrthoEquiv S⁻¹ a=x:=by
    rw [←hS,←plate_ortho_apply_mul S⁻¹ S,inv_mul_cancel]
    change (1:Matrix (Fin d) (Fin d) ℝ)*ᵥx=x
    exact Matrix.one_mulVec _
  have hIa:Integrable (plateSphereF F a) (plateOGHaar d):=by
    rw [←hS];exact plate_sphere_slice_integrable S F x hI
  have hE:=plate_haar_entry_equivariant F k S⁻¹ a hIa
  rw [hSa,plate_haar_entry_axis F k i r hIa] at hE
  rw [(plateOrthoEquiv S⁻¹).map_smul] at hE
  have hAxis:plateOrthoEquiv S⁻¹ (plateRadialAxis i 1)=r⁻¹•x:=by
    change plateOrthoEquiv S⁻¹ (plateRadialAxis i r)=x at hSa
    rw [plate_axis_smul] at hSa
    rw [(plateOrthoEquiv S⁻¹).map_smul] at hSa
    rw [←hSa,smul_smul,inv_mul_cancel₀ hx.ne',one_smul]
  rw [hAxis] at hE
  have hEJ:=congrFun hE j
  simp only [Pi.smul_apply,smul_eq_mul] at hEJ
  rw [hEJ]
  simp [r,div_eq_mul_inv,mul_comm (actualRadius x)⁻¹ (x j)]

/-- The trace-weighted orthogonal Haar average is genuinely of angular
degree one, with measurable radial coefficient profiles. No harmonic
decomposition or angular regularity is assumed. -/
theorem plate_haar_trace_degree_one {d:ℕ}(F:(Fin d→ℝ)→ℝ)(i:Fin d)
    (x:Fin d→ℝ)(hx:0<actualRadius x)
    (hI:Integrable (plateSphereF F x) (plateOGHaar d)):
    plateHaarAvgF (plateTraceWeight d) F x=
      ∑j,plateDegreeOneProfile F i j (actualRadius x)*(x j/actualRadius x):=by
  rw [plate_haar_trace_entry_sum F x hI,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [plate_degree_one_entry_formula F i j j x hx hI]
  unfold plateDegreeOneProfile
  ring

#print axioms plate_haar_entry_axis
#print axioms plate_degree_one_profiles_meas
#print axioms plate_haar_trace_degree_one
end
end ChasmanFreePlate
