import ScottActualLowEnergyOrbital

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d n s:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1800000

def tagProductIndex (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3):Fin (d+3)≃Fin (n+1)×Fin 3 where
  toFun x:=Sum.elim (fun j=>((idx j).1.succ,(idx j).2)) (fun a=>(0,a)) (e x)
  invFun p:=Fin.cases (e.symm (.inr p.2)) (fun i=>e.symm (.inl (idx.symm (i,p.2)))) p.1
  left_inv x:=by
    rcases h:e x with j|a
    · simp [h];rw [←h,e.symm_apply_apply]
    · simp [h];rw [←h,e.symm_apply_apply]
  right_inv p:=by
    rcases p with ⟨i,a⟩
    induction i using Fin.cases with
    | zero=>simp
    | succ i=>simp

theorem tag_product_index_zero (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)(a:Fin 3):
    (tagProductIndex e idx).symm (0,a)=e.symm (.inr a):=rfl

theorem tag_product_index_succ (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)(j:Fin n)(a:Fin 3):
    (tagProductIndex e idx).symm (j.succ,a)=e.symm (.inl (idx.symm (j,a))):=rfl

theorem tag_product_position_zero (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)(x:Space (d+3)):
    electronPosition (tagProductIndex e idx) x 0=(physicalCoordinateSplit e x).2:=by
  ext a
  change x ((tagProductIndex e idx).symm (0,a))=((physicalCoordinateSplit e x).2) a
  rw [tag_product_index_zero,split_right_apply]

theorem tag_product_position_succ (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)(x:Space (d+3))(j:Fin n):
    electronPosition (tagProductIndex e idx) x j.succ=WithLp.toLp 2 (fun a=>(physicalCoordinateSplit e x).1 (idx.symm (j,a))):=by
  -- The ion may have any finite Cartesian dimension, not necessarily represented as a prior tag.
  ext a
  change x ((tagProductIndex e idx).symm (j.succ,a))=((physicalCoordinateSplit e x).1) (idx.symm (j,a))
  rw [tag_product_index_succ,split_left_apply]

def ionicSplitLeft (e:Fin (d+3)≃Fin d⊕Fin 3):Space (d+3)→ₗ[ℝ] Space d where
  toFun x:=(physicalCoordinateSplit e x).1
  map_add' x y:=by ext j;simp [split_left_apply,PiLp.add_apply]
  map_smul' a x:=by ext j;simp [split_left_apply,PiLp.smul_apply]

def ionicSplitRight (e:Fin (d+3)≃Fin d⊕Fin 3):Space (d+3)→ₗ[ℝ] Space 3 where
  toFun x:=(physicalCoordinateSplit e x).2
  map_add' x y:=by ext j;simp [split_right_apply,PiLp.add_apply]
  map_smul' a x:=by ext j;simp [split_right_apply,PiLp.smul_apply]

def spinTagEmbedLinear (t:Fin s):SpinSpace n s→ₗ[ℂ] SpinSpace (n+1) s where
  toFun v:=WithLp.toLp 2 fun f=>if f 0=t then v (fun i=>f i.succ) else 0
  map_add' v w:=by ext f;by_cases h:f 0=t <;> simp [h,PiLp.add_apply]
  map_smul' a v:=by ext f;by_cases h:f 0=t <;> simp [h,PiLp.smul_apply]

theorem spin_tag_embed_norm_sq (t:Fin s)(v:SpinSpace n s):
    ‖spinTagEmbedLinear t v‖^2=‖v‖^2:=by
  simp only [EuclideanSpace.norm_sq_eq]
  have he (f:Fin (n+1)→Fin s):(spinTagEmbedLinear t v) f=if f 0=t then v (fun i=>f i.succ) else 0:=rfl
  simp only [he]
  let e:((Fin (n+1)→Fin s))≃Fin s×(Fin n→Fin s):=(Fin.consEquiv (fun _=>Fin s)).symm
  have h:=Fintype.sum_equiv e (fun f=>‖if f 0=t then v (fun i=>f i.succ) else 0‖^2)
    (fun p:Fin s×(Fin n→Fin s)=>if p.1=t then ‖v p.2‖^2 else 0) (by
      intro f
      by_cases h:f 0=t <;> simp [e,Fin.consEquiv,h] <;> rfl)
  rw [h,Fintype.sum_prod_type]
  simp

def spinTagEmbed (t:Fin s):SpinSpace n s→ₗᵢ[ℂ] SpinSpace (n+1) s where
  toLinearMap:=spinTagEmbedLinear t
  norm_map' v:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (spin_tag_embed_norm_sq t v)

def taggedProductField (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)(φ:Space d→SpinSpace n s)
    (f:Space 3→ℂ)(x:Space (d+3)):SpinSpace (n+1) s:=
  f ((physicalCoordinateSplit e x).2) • spinTagEmbed t (φ ((physicalCoordinateSplit e x).1))

theorem tagged_product_norm_sq (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)(φ:Space d→SpinSpace n s)
    (f:Space 3→ℂ)(x:Space (d+3)):
    ‖taggedProductField e t φ f x‖^2=‖φ ((physicalCoordinateSplit e x).1)‖^2*‖f ((physicalCoordinateSplit e x).2)‖^2:=by
  rw [taggedProductField,norm_smul,(spinTagEmbed t).norm_map]
  ring

theorem tagged_product_smooth (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)(φ:Space d→SpinSpace n s)
    (hφ:ContDiff ℝ ∞s φ)(f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f):
    ContDiff ℝ ∞s (taggedProductField e t φ f):=by
  let J:SpinSpace n s→L[ℝ] SpinSpace (n+1) s:=(spinTagEmbed t).toContinuousLinearMap.restrictScalars ℝ
  let U:Space (d+3)→L[ℝ] Space d:=(ionicSplitLeft e).toContinuousLinearMap
  let V:Space (d+3)→L[ℝ] Space 3:=(ionicSplitRight e).toContinuousLinearMap
  have h1:ContDiff ℝ ∞s (fun x=>f (V x)):=hf.comp V.contDiff
  have h2:ContDiff ℝ ∞s (fun x=>J (φ (U x))):=J.contDiff.comp (hφ.comp U.contDiff)
  change ContDiff ℝ ∞s (fun x=>f (V x) • J (φ (U x)))
  have hR:ContDiff ℝ ∞s (fun x=>(f (V x)).re):=Complex.reCLM.contDiff.comp h1
  have hI:ContDiff ℝ ∞s (fun x=>(f (V x)).im):=Complex.imCLM.contDiff.comp h1
  have h:= (hR.smul h2).add (hI.smul (h2.const_smul Complex.I))
  convert h using 1
  funext x
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,←add_smul]
  congr 1
  exact (Complex.re_add_im (f (V x))).symm

end
end ScottKinetic
#print axioms ScottKinetic.tag_product_position_zero
#print axioms ScottKinetic.tag_product_position_succ
#print axioms ScottKinetic.spin_tag_embed_norm_sq
#print axioms ScottKinetic.tagged_product_norm_sq
#print axioms ScottKinetic.tagged_product_smooth
