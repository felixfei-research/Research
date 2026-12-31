import OseenActualHardyClosure
import OseenActualVariationSupport
open MeasureTheory Set Filter BigOperators
open scoped ContDiff
noncomputable section
namespace OseenStability
def project (v:V→V) (x:V) : V := fun i=>v x i-radial x i*dot (radial x) (v x)
def projGrad (v:V→V) (J:V→M) (x:V) : M := fun i j=>
  J x i j-radial x i*matVec (trans (J x)) (radial x) j-
    proj (radial x) i j*dot (radial x) (fun l=>radialQuotient (fun y=>v y l) x)-
    radial x i*(radialQuotient (fun y=>v y j) x-radial x j*dot (radial x) (fun l=>radialQuotient (fun y=>v y l) x))

theorem project_tangent (v:V→V) (x:V) : dot (radial x) (project v x)=0 := by
  by_cases hx:x=0
  · subst x;simp [radial,radius,r2,dot]
  · have hu:=radial_unit x hx
    unfold project dot at *
    linear_combination -(radial x 0*v x 0+radial x 1*v x 1+radial x 2*v x 2)*hu

theorem project_eq_self (v:V→V) (x:V) (h:dot (radial x) (v x)=0) : project v x=v x := by
  funext i;simp [project,h]

theorem project_smooth (v:V→V) (h:compactCore v) (hs:∀ i,ContDiff ℝ 3 (fun x=>v x i)) (i:Fin 3):
    ContDiff ℝ 3 (fun x=>project v x i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    have hn:(0:V)∉supportK v:=supportK_avoidOrigin v h
    have he:∀ᶠ y in nhds (0:V),y∉supportK v :=
      (supportK_compact v h).isClosed.isOpen_compl.mem_nhds hn
    apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp [project,(outsideK_zero v y hy).1,dot]
  · have hr : ContDiffAt ℝ 3 radius x := by
      have hh:ContDiff ℝ 3 r2:=by unfold r2 dot;fun_prop
      exact hh.contDiffAt.sqrt (r2_pos x hx).ne'
    have he(i:Fin 3):ContDiffAt ℝ 3 (fun y=>radial y i) x := by
      have hi:ContDiff ℝ 3 (fun y:V=>y i):=by fun_prop
      exact hi.contDiffAt.div hr (radius_pos x hx).ne'
    have hdot:ContDiffAt ℝ 3 (fun y=>dot (radial y) (v y)) x :=
      (((he 0).mul (hs 0).contDiffAt).add ((he 1).mul (hs 1).contDiffAt)).add ((he 2).mul (hs 2).contDiffAt)
    exact (hs i).contDiffAt.sub ((he i).mul hdot)

theorem project_supportK (v:V→V) (h:compactCore v) (i:Fin 3) :
    tsupport (fun x=>project v x i)⊆supportK v := by
  apply closure_minimal _ (supportK_compact v h).isClosed
  intro x hx
  by_contra hnot
  exact hx (by simp [project,(outsideK_zero v x hnot).1,dot])

theorem project_compactCore (v:V→V) (h:compactCore v) (hs:∀ i,ContDiff ℝ 3 (fun x=>v x i)) :
    compactCore (project v) := by
  refine ⟨fun i=>(project_smooth v h hs i).of_le (by norm_num),fun i=>(supportK_compact v h).of_isClosed_subset (isClosed_tsupport _) (project_supportK v h i),?_⟩
  intro i
  exact notMem_tsupport_iff_eventuallyEq.mp (fun hi=>supportK_avoidOrigin v h (project_supportK v h i hi))

theorem actual_pd_projection (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun x=>v x i)) (x:V) (hx:x≠0) (i j:Fin 3) :
    pd (fun y=>project v y i) j x=projGrad v (jet v) x i j := by
  have hv(i:Fin 3):DifferentiableAt ℝ (fun y=>v y i) x := (hs i).differentiable (by norm_num) x
  have he(i:Fin 3):DifferentiableAt ℝ (fun y=>radial y i) x:=radial_hasFDeriv x hx i
  have hd:DifferentiableAt ℝ (fun y=>dot (radial y) (v y)) x :=
    (((he 0).mul (hv 0)).add ((he 1).mul (hv 1))).add ((he 2).mul (hv 2))
  have hh := (hv i).hasFDerivAt.sub ((he i).hasFDerivAt.mul hd.hasFDerivAt)
  unfold pd project
  rw [show fderiv ℝ (fun y=>v y i-radial y i*dot (radial y) (v y)) x = _ from hh.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hd' := pd_dot radial v x j he hv
  unfold pd at hd'
  rw [hd']
  have he' (i:Fin 3): (fderiv ℝ (fun y=>radial y i) x) (basis j)=proj (radial x) i j/radius x :=
    pd_radial x hx i j
  simp_rw [he']
  unfold projGrad radialQuotient dot matVec trans jet pd
  fin_cases j <;> simp [proj,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
    show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
    div_eq_mul_inv] <;> simp only [dot] <;> ring

theorem actual_project_gradient (v:V→V) (h:compactCore v) :
    jet (project v) =projGrad v (jet v) := by
  funext x i j
  by_cases hx:x=0
  · subst x
    have hn:(0:V)∉supportK v:=supportK_avoidOrigin v h
    have he:∀ᶠ y in nhds (0:V),y∉supportK v :=
      (supportK_compact v h).isClosed.isOpen_compl.mem_nhds hn
    have hv:(fun y=>project v y i)=ᶠ[nhds (0:V)] 0 := by
      filter_upwards [he] with y hy
      simp [project,(outsideK_zero v y hy).1,dot]
    have hh : jet (project v) 0 i j=0 := by unfold jet pd;rw [hv.fderiv_eq];simp
    rw [hh]
    simp [projGrad,jet_zero v h,v_zero v h,radialQuotient,matVec,trans,dot]
  · exact actual_pd_projection v (fun i=>(h.1 i).of_le (by norm_num)) x hx i j

#print axioms project_compactCore
#print axioms actual_project_gradient
end OseenStability
