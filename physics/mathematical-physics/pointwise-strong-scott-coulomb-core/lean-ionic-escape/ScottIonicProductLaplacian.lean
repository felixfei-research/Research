import ScottIonicProductNorm

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d n s:ℕ}
set_option maxHeartbeats 1800000

theorem ionic_split_left_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin d):
    ionicSplitLeft e (kineticBasis (e.symm (.inl j)))=kineticBasis j:=by
  ext k
  change ((physicalCoordinateSplit e (kineticBasis (e.symm (.inl j)))).1) k=_
  rw [split_left_apply]
  simp [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem ionic_split_right_left_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin d):
    ionicSplitRight e (kineticBasis (e.symm (.inl j)))=0:=by
  ext k
  change ((physicalCoordinateSplit e (kineticBasis (e.symm (.inl j)))).2) k=_
  rw [split_right_apply]
  simp [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem ionic_split_right_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin 3):
    ionicSplitRight e (kineticBasis (e.symm (.inr j)))=kineticBasis j:=by
  ext k
  change ((physicalCoordinateSplit e (kineticBasis (e.symm (.inr j)))).2) k=_
  rw [split_right_apply]
  simp [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem ionic_split_left_right_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin 3):
    ionicSplitLeft e (kineticBasis (e.symm (.inr j)))=0:=by
  ext k
  change ((physicalCoordinateSplit e (kineticBasis (e.symm (.inr j)))).1) k=_
  rw [split_left_apply]
  simp [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

theorem tagged_product_first (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 1 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 1 f)(k x:Space (d+3)):
    realDir (taggedProductField e t φ f) k x=
      realDir f (ionicSplitRight e k) (ionicSplitRight e x) • spinTagEmbed t (φ (ionicSplitLeft e x))+
      f (ionicSplitRight e x) • spinTagEmbed t (realDir φ (ionicSplitLeft e k) (ionicSplitLeft e x)):=by
  let J:SpinSpace n s→L[ℝ] SpinSpace (n+1) s:=(spinTagEmbed t).toContinuousLinearMap.restrictScalars ℝ
  let U:Space (d+3)→L[ℝ] Space d:=(ionicSplitLeft e).toContinuousLinearMap
  let V:Space (d+3)→L[ℝ] Space 3:=(ionicSplitRight e).toContinuousLinearMap
  have hA:=((hf.differentiable (by norm_num)) (V x)).hasFDerivAt.comp x V.hasFDerivAt
  have hB:=J.hasFDerivAt.comp x (((hφ.differentiable (by norm_num)) (U x)).hasFDerivAt.comp x U.hasFDerivAt)
  have h:=hA.fun_smul hB
  change (fderiv ℝ (fun y=>(f ∘ ⇑V) y • (⇑J ∘ φ ∘ ⇑U) y) x) k=
    (fderiv ℝ f (V x) (V k)) • J (φ (U x))+f (V x) • J (fderiv ℝ φ (U x) (U k))
  rw [h.fderiv]
  simp [add_comm]

theorem tagged_product_first_left (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 1 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 1 f)(j:Fin d):
    realDir (taggedProductField e t φ f) (kineticBasis (e.symm (.inl j)))=
      taggedProductField e t (realDir φ (kineticBasis j)) f:=by
  funext x
  rw [tagged_product_first e t φ hφ f hf,ionic_split_left_basis,ionic_split_right_left_basis]
  simp [realDir,taggedProductField,ionicSplitLeft,ionicSplitRight]

theorem tagged_product_first_right (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 1 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 1 f)(j:Fin 3):
    realDir (taggedProductField e t φ f) (kineticBasis (e.symm (.inr j)))=
      taggedProductField e t φ (realDir f (kineticBasis j)):=by
  funext x
  rw [tagged_product_first e t φ hφ f hf,ionic_split_right_basis,ionic_split_left_right_basis]
  simp [realDir,taggedProductField,ionicSplitLeft,ionicSplitRight]

theorem tagged_product_second_left (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 2 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 2 f)(j:Fin d):
    realDir (realDir (taggedProductField e t φ f) (kineticBasis (e.symm (.inl j)))) (kineticBasis (e.symm (.inl j)))=
      taggedProductField e t (realDir (realDir φ (kineticBasis j)) (kineticBasis j)) f:=by
  rw [tagged_product_first_left e t φ (hφ.of_le (by norm_num)) f (hf.of_le (by norm_num))]
  exact tagged_product_first_left e t _ (realDir_contDiff φ hφ _) f (hf.of_le (by norm_num)) j

theorem tagged_product_second_right (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 2 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 2 f)(j:Fin 3):
    realDir (realDir (taggedProductField e t φ f) (kineticBasis (e.symm (.inr j)))) (kineticBasis (e.symm (.inr j)))=
      taggedProductField e t φ (realDir (realDir f (kineticBasis j)) (kineticBasis j)):=by
  rw [tagged_product_first_right e t φ (hφ.of_le (by norm_num)) f (hf.of_le (by norm_num))]
  exact tagged_product_first_right e t φ (hφ.of_le (by norm_num)) _ (realDir_contDiff f hf _) j

/-- The full Cartesian negative Laplacian of the actual ionic-orbital
product separates exactly between the ion and the escaping electron. -/
theorem tagged_product_laplacian (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 2 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 2 f)(x:Space (d+3)):
    negLap (taggedProductField e t φ f) x=
      taggedProductField e t (negLap φ) f x+taggedProductField e t φ (negLap f) x:=by
  change -(∑ i:Fin (d+3),realDir (realDir (taggedProductField e t φ f) (kineticBasis i)) (kineticBasis i) x)=
    taggedProductField e t (fun y=> -(∑ j:Fin d,realDir (realDir φ (kineticBasis j)) (kineticBasis j) y)) f x+
    taggedProductField e t φ (fun y=> -(∑ j:Fin 3,realDir (realDir f (kineticBasis j)) (kineticBasis j) y)) x
  have he:=Fintype.sum_equiv e
    (fun i=>realDir (realDir (taggedProductField e t φ f) (kineticBasis i)) (kineticBasis i) x)
    (fun j=>realDir (realDir (taggedProductField e t φ f) (kineticBasis (e.symm j))) (kineticBasis (e.symm j)) x)
    (fun i=>by simp)
  rw [he,Fintype.sum_sum_type]
  simp_rw [tagged_product_second_left e t φ hφ f hf,tagged_product_second_right e t φ hφ f hf]
  simp only [taggedProductField,neg_add_rev,←map_sum,←Finset.smul_sum,Finset.sum_smul,map_neg,smul_neg,neg_smul]
  abel

end
end ScottKinetic
#print axioms ScottKinetic.tagged_product_first_left
#print axioms ScottKinetic.tagged_product_first_right
#print axioms ScottKinetic.tagged_product_laplacian
