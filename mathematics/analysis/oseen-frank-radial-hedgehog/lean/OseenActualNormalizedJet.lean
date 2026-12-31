import OseenActualTimeJet
import OseenActualCompactStability
noncomputable section
namespace OseenStability
def normalized (e v:V) (t:ℝ) : V := fun i=>normalizer (dot v v) t*(e i+t*v i)
def normalizedJ (e v:V) (E J:M) (t:ℝ) : M := fun i j=>
  normalizer (dot v v) t*(E i j+t*J i j)-
    t^2*(normalizer (dot v v) t)^3*(e i+t*v i)*matVec (trans J) v j

theorem normalized_component_timeJet (e v:V) (i:Fin 3) :
    JetAtZero (fun t=>normalized e v t i) (e i) (v i) (-dot v v*e i) := by
  have h:= (jet_normalizer (dot v v) (dot_self_nonneg v)).mul
    ((jet_const (e i)).add (jet_id.mul (jet_const (v i))))
  convert h using 1 <;> ring

theorem normalizedJ_component_timeJet (e v:V) (E J:M) (i j:Fin 3) :
    JetAtZero (fun t=>normalizedJ e v E J t i j) (E i j) (J i j)
      (-dot v v*E i j-2*e i*matVec (trans J) v j) := by
  let s:=dot v v
  have hg:=jet_normalizer s (dot_self_nonneg v)
  have h1:=hg.mul ((jet_const (E i j)).add (jet_id.mul (jet_const (J i j))))
  have hg3:=((hg.mul hg).mul hg)
  have h2:=(((jet_id.sq.mul hg3).mul ((jet_const (e i)).add (jet_id.mul (jet_const (v i))))).mul
    (jet_const (matVec (trans J) v j)))
  have hh:=h1.sub h2
  convert hh using 1
  · funext t; unfold normalizedJ; dsimp [s]; ring
  · ring
  · ring
  · dsimp [s]; ring

def actualVariation (v:V→V) (t:ℝ) (x:V) : V := normalized (radial x) (v x) t
def actualVariationJet (v:V→V) (t:ℝ) (x:V) : M :=
    normalizedJ (radial x) (v x) (jet radial x) (jet v x) t

theorem pd_norm_sq (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun y=>v y i)) (x:V) (j:Fin 3) :
    pd (fun y=>dot (v y) (v y)) j x=2*matVec (trans (jet v x)) (v x) j := by
  have hd:=fun i=>(hs i).differentiable (by norm_num) x
  rw [pd_dot v v x j hd hd]
  simp [dot,matVec,trans,jet]
  ring

theorem pd_normalizer_field (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun y=>v y i)) (t:ℝ) (x:V) (j:Fin 3) :
    pd (fun y=>normalizer (dot (v y) (v y)) t) j x =
      -t^2*(normalizer (dot (v x) (v x)) t)^3*matVec (trans (jet v x)) (v x) j := by
  have hd : DifferentiableAt ℝ (fun y=>dot (v y) (v y)) x := by
    unfold dot
    exact ((((hs 0).differentiable (by norm_num) x).mul ((hs 0).differentiable (by norm_num) x)).add
      (((hs 1).differentiable (by norm_num) x).mul ((hs 1).differentiable (by norm_num) x))).add
      (((hs 2).differentiable (by norm_num) x).mul ((hs 2).differentiable (by norm_num) x))
  have hh:HasFDerivAt (fun y=>1+dot (v y) (v y)*t^2) _ x :=
    (hasFDerivAt_const (c:=(1:ℝ)) x).add (hd.hasFDerivAt.mul_const (t^2))
  have hpos:=normDenom_pos (dot (v x) (v x)) t (dot_self_nonneg _)
  have hr := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hh
  have hi := (hasDerivAt_inv (Real.sqrt_pos.2 hpos).ne').comp_hasFDerivAt x hr
  unfold pd normalizer
  rw [show fderiv ℝ (fun y=> (Real.sqrt (1+dot (v y) (v y)*t^2))⁻¹) x=_ from hi.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,smul_eq_mul]
  rw [←pd,pd_norm_sq v hs x j]
  field_simp [(Real.sqrt_pos.2 hpos).ne']
  <;> ring

theorem normalizer_field_differentiable (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun y=>v y i)) (t:ℝ) (x:V) :
    DifferentiableAt ℝ (fun y=>normalizer (dot (v y) (v y)) t) x := by
  have hd : DifferentiableAt ℝ (fun y=>dot (v y) (v y)) x := by
    unfold dot
    exact ((((hs 0).differentiable (by norm_num) x).mul ((hs 0).differentiable (by norm_num) x)).add
      (((hs 1).differentiable (by norm_num) x).mul ((hs 1).differentiable (by norm_num) x))).add
      (((hs 2).differentiable (by norm_num) x).mul ((hs 2).differentiable (by norm_num) x))
  have hh : DifferentiableAt ℝ (fun y=>1+dot (v y) (v y)*t^2) x :=
    (differentiableAt_const (c:=(1:ℝ))).add (hd.mul_const _)
  have hpos:=normDenom_pos (dot (v x) (v x)) t (dot_self_nonneg _)
  exact (hh.sqrt hpos.ne').fun_inv (Real.sqrt_pos.2 hpos).ne'

theorem actual_variation_jet (v:V→V) (hs:∀ i,ContDiff ℝ 1 (fun y=>v y i)) (t:ℝ) (x:V) (hx:x≠0) :
    jet (actualVariation v t) x=actualVariationJet v t x := by
  funext i j
  have hd1:=normalizer_field_differentiable v hs t x
  have hd2 := (radial_hasFDeriv x hx i).add (((hs i).differentiable (by norm_num) x).const_mul t)
  have hh := hd1.hasFDerivAt.mul hd2.hasFDerivAt
  unfold jet actualVariation normalized pd actualVariationJet normalizedJ
  rw [show fderiv ℝ (fun y=>normalizer (dot (v y) (v y)) t*(radial y i+t*v y i)) x=_ from hh.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hd2' := ((radial_hasFDeriv x hx i).hasFDerivAt.add
      ((((hs i).differentiable (by norm_num) x).hasFDerivAt).const_mul t)).fderiv
  rw [hd2']
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hp:=pd_normalizer_field v hs t x j
  unfold pd at hp
  rw [hp]
  simp [jet,pd,Pi.add_apply]
  ring

#print axioms normalized_component_timeJet
#print axioms normalizedJ_component_timeJet
#print axioms actual_variation_jet
end OseenStability
