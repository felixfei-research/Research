import ASEPActualPalmTrueEnergyWeakLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualLinearMapRangeBoundedFactor {M H E:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G:M→ₗ[ℂ] H) (T:M→ₗ[ℂ] E) (B:ℝ) (hB:0≤B) (hT:∀m,‖T m‖≤B*‖G m‖):
    ∃S:(LinearMap.range G).topologicalClosure→L[ℂ] E,∀m,
      S ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩=T m:=by
  let K:=LinearMap.range G
  let Q:=K.topologicalClosure
  have hker:LinearMap.ker G≤LinearMap.ker T:=by
    intro m hm
    rw [LinearMap.mem_ker] at hm ⊢
    have h:=hT m
    rw [hm,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let T0:K→ₗ[ℂ] E:=(LinearMap.ker G).liftQ T hker |>.comp G.quotKerEquivRange.symm.toLinearMap
  have hT0(m:M):T0 (G.rangeRestrict m)=T m:=by
    have hE:G.quotKerEquivRange.symm (G.rangeRestrict m)=Submodule.Quotient.mk m:=
      (LinearEquiv.symm_apply_eq G.quotKerEquivRange).mpr (Subtype.ext (G.quotKerEquivRange_apply_mk m).symm)
    change (LinearMap.ker G).liftQ T hker (G.quotKerEquivRange.symm (G.rangeRestrict m))=_
    rw [hE,Submodule.liftQ_apply]
  have hBound:∀x:K,‖T0 x‖≤B*‖x‖:=by
    intro x
    obtain ⟨m,hm⟩:=x.2
    have hx:G.rangeRestrict m=x:=Subtype.ext hm
    rw [←hx,hT0]
    exact hT m
  let R:=T0.mkContinuous B hBound
  let j:K→L[ℂ] Q:=(Submodule.inclusion K.le_topologicalClosure).mkContinuous 1 (fun x=>by simp)
  have hj:Isometry j:=by
    apply Isometry.of_dist_eq
    intro x y
    rfl
  have hd:DenseRange j:=by
    intro x
    apply closure_subtype.mpr
    have hset:Subtype.val '' Set.range j=(K:Set H):=by
      ext y
      constructor
      · rintro ⟨z,⟨b,rfl⟩,rfl⟩;exact b.2
      · intro hy;exact ⟨j ⟨y,hy⟩,⟨_,rfl⟩,rfl⟩
    rw [hset,←Submodule.topologicalClosure_coe]
    exact x.2
  refine ⟨R.extend j hd hj.isUniformInducing,?_⟩
  intro m
  have he:j (G.rangeRestrict m)=⟨G m,K.le_topologicalClosure ⟨m,rfl⟩⟩:=rfl
  rw [←he,ContinuousLinearMap.extend_eq]
  exact hT0 m

theorem actualLinearMapEnergyDualRiesz {M H:Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G:M→ₗ[ℂ] H) (T:M→ₗ[ℂ] ℂ)
    (B:ℝ) (hB:0≤B) (hT:∀m,‖T m‖≤B*‖G m‖):
    ∃ v∈(LinearMap.range G).topologicalClosure,∀m,inner ℂ v (G m)=T m:=by
  obtain ⟨S,hS⟩:=actualLinearMapRangeBoundedFactor G T B hB hT
  let K:=(LinearMap.range G).topologicalClosure
  haveI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v:K:=(InnerProductSpace.toDual ℂ K).symm S
  refine ⟨v.1,v.2,fun m=>?_⟩
  have h:=InnerProductSpace.toDual_symm_apply (x:=⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩) (y:=S)
  change inner ℂ v.1 (G m)=S ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩ at h
  exact h.trans (hS m)

#print axioms actualLinearMapRangeBoundedFactor
#print axioms actualLinearMapEnergyDualRiesz
end
end ASEPTwoPin
