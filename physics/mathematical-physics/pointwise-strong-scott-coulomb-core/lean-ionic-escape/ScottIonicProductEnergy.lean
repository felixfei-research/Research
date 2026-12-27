import ScottIonicProductLaplacian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap ComplexConjugate
variable {d n s:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1600000

def kineticDensity {m:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space m→H)(x:Space m):ℝ:=(⟪f x,negLap f x⟫_ℂ).re

theorem kinetic_density_integrable {m:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space m→H)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):Integrable (kineticDensity f):=by
  have hC:Continuous (kineticDensity f):=Complex.continuous_re.comp (hf.continuous.inner (compact_negLap_continuous f hf))
  have hS:HasCompactSupport (kineticDensity f):=hs.mono' (fun x hx=>subset_tsupport _ (fun hz=>hx (by simp [kineticDensity,hz])))
  exact hC.integrable_of_hasCompactSupport hS

theorem compact_free_energy_real_integral {m:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space m→H)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    let u:=compactFreeDom f hf hs
    (⟪(u:Lp H 2 (volume:Measure (Space m))),actualFreeKinetic u⟫_ℂ).re=∫ x,kineticDensity f x:=by
  intro u
  rw [show u=compactFreeDom f hf hs from rfl,compact_free_energy_integral]
  have hC:Continuous (fun x=>⟪f x,negLap f x⟫_ℂ):=hf.continuous.inner (compact_negLap_continuous f hf)
  have hS:HasCompactSupport (fun x=>⟪f x,negLap f x⟫_ℂ):=hs.mono' (fun x hx=>subset_tsupport _ (fun hz=>hx (by simp [hz])))
  exact (Complex.reCLM.integral_comp_comm (hC.integrable_of_hasCompactSupport hS)).symm

theorem tagged_product_energy_density (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ 2 φ)(f:Space 3→ℂ)(hf:ContDiff ℝ 2 f)(x:Space (d+3)):
    kineticDensity (taggedProductField e t φ f) x=
      kineticDensity φ (physicalCoordinateSplit e x).1 * ‖f (physicalCoordinateSplit e x).2‖^2+
      ‖φ (physicalCoordinateSplit e x).1‖^2 * kineticDensity f (physicalCoordinateSplit e x).2:=by
  unfold kineticDensity
  rw [tagged_product_laplacian e t φ hφ f hf,inner_add_right]
  let y:=(physicalCoordinateSplit e x).1
  let z:=(physicalCoordinateSplit e x).2
  simp only [taggedProductField,inner_smul_left,inner_smul_right,(spinTagEmbed t).inner_map_map]
  change (f z*(conj (f z)*⟪φ y,negLap φ y⟫_ℂ)+negLap f z*(conj (f z)*⟪φ y,φ y⟫_ℂ)).re=_
  have hff:conj (f z)*f z=(‖f z‖:ℂ)^2:=by
    have h:=inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (f z)
    rw [RCLike.inner_apply'] at h
    exact h
  have hfd:conj (f z)*negLap f z=⟪f z,negLap f z⟫_ℂ:=(RCLike.inner_apply' _ _).symm
  rw [←mul_assoc,←mul_assoc,mul_comm (f z) (conj (f z)),mul_comm (negLap f z) (conj (f z)),hff,hfd,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re,Complex.mul_im,RCLike.ofReal_re,RCLike.ofReal_im,y,z]
  ring

theorem tagged_product_free_energy (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f):
    let u:=compactFreeDom φ ((contDiff_infty.mp hφ) 2) hφS
    let v:=compactFreeDom f ((contDiff_infty.mp hf) 2) hfS
    let w:=compactFreeDom (taggedProductField e t φ f)
      ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS)
    (⟪(w:Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (d+3)))),actualFreeKinetic w⟫_ℂ).re=
      (⟪(u:Lp (SpinSpace n s) 2 (volume:Measure (Space d))),actualFreeKinetic u⟫_ℂ).re*‖(v:Lp ℂ 2 (volume:Measure (Space 3)))‖^2+
      ‖(u:Lp (SpinSpace n s) 2 (volume:Measure (Space d)))‖^2*(⟪(v:Lp ℂ 2 (volume:Measure (Space 3))),actualFreeKinetic v⟫_ℂ).re:=by
  intro u v w
  rw [show u=compactFreeDom φ ((contDiff_infty.mp hφ) 2) hφS from rfl,
    show v=compactFreeDom f ((contDiff_infty.mp hf) 2) hfS from rfl,
    show w=compactFreeDom (taggedProductField e t φ f)
      ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS) from rfl]
  rw [compact_free_energy_real_integral,compact_free_energy_real_integral,compact_free_energy_real_integral]
  change (∫ x,kineticDensity (taggedProductField e t φ f) x)=
    (∫ y,kineticDensity φ y)*‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖^2+
    ‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖^2*(∫ z,kineticDensity f z)
  unfold compactSmoothL2
  rw [l2_norm_sq_physical,l2_norm_sq_physical]
  simp_rw [tagged_product_energy_density e t φ ((contDiff_infty.mp hφ) 2) f ((contDiff_infty.mp hf) 2)]
  let T:=physicalCoordinateSplit e
  let g:=fun p:Space d×Space 3=>kineticDensity φ p.1*‖f p.2‖^2
  let h:=fun p:Space d×Space 3=>‖φ p.1‖^2*kineticDensity f p.2
  change (∫ x,g (T x)+h (T x))=_
  rw [(physical_coordinate_split_measure e).integral_comp T.measurableEmbedding (fun p=>g p+h p)]
  have hg:Integrable g ((volume:Measure (Space d)).prod volume):=
    (kinetic_density_integrable φ ((contDiff_infty.mp hφ) 2) hφS).mul_prod
      (hf.continuous.memLp_of_hasCompactSupport hfS (p:=2)).norm.integrable_sq
  have hh:Integrable h ((volume:Measure (Space d)).prod volume):=
    (hφ.continuous.memLp_of_hasCompactSupport hφS (p:=2)).norm.integrable_sq.mul_prod
      (kinetic_density_integrable f ((contDiff_infty.mp hf) 2) hfS)
  rw [integral_add hg hh]
  exact congrArg₂ HAdd.hAdd
    (integral_prod_mul (L:=ℝ) (fun y:Space d=>kineticDensity φ y) (fun z:Space 3=>‖f z‖^2))
    (integral_prod_mul (L:=ℝ) (fun y:Space d=>‖φ y‖^2) (fun z:Space 3=>kineticDensity f z))

end
end ScottKinetic
#print axioms ScottKinetic.compact_free_energy_real_integral
#print axioms ScottKinetic.tagged_product_energy_density
#print axioms ScottKinetic.tagged_product_free_energy
