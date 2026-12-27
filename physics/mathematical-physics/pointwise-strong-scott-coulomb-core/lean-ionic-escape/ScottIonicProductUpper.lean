import ScottIonicProductPotential

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2500000

theorem molecular_energy_split {d N:ℕ}(idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (f:Space (d+3)→SpinSpace N s)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    let u:=compactFreeDom f hf hs
    (⟪(u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))),molecularHamiltonian idx R Z u⟫_ℂ).re=
      (⟪(u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))),actualFreeKinetic u⟫_ℂ).re+
      ∫ x,molecularPotential idx R Z x*‖f x‖^2:=by
  intro u
  let V:=cartesianTotalPotential (H:=SpinSpace N s) (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z)
  change (⟪(u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))),actualFreeKinetic u+V u⟫_ℂ).re=_
  rw [inner_add_right,Complex.add_re]
  rw [(molecular_potential_energy_integral idx R Z f hf hs).2]

/-- On the actual labeled ionic-orbital product, the nuclear attraction
of the remote electron is nonpositive and its cross repulsion is at most
n/Q on the product support. No singular potential terms are dropped
before their actual graph integrability has been verified. -/
theorem tagged_product_potential_upper (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D Q:ℝ)(hQ:0<Q)(hY:∀ y,φ y≠0→‖y‖≤D)(hX:∀ x,‖x‖≤D+Q→f x=0):
    (∫ x,molecularPotential (tagProductIndex e idx) R Z x*‖taggedProductField e t φ f x‖^2)≤
      ((∫ y,molecularPotential idx R Z y*‖φ y‖^2)+(n:ℝ)/Q*(∫ y,‖φ y‖^2))*(∫ x,‖f x‖^2):=by
  let T:=physicalCoordinateSplit e
  let g:=fun y:Space (k+3)=>molecularPotential idx R Z y*‖φ y‖^2+(n:ℝ)/Q*‖φ y‖^2
  let b:=fun x:Space 3=>‖f x‖^2
  let G:=fun p:Space (k+3)×Space 3=>g p.1*b p.2
  have hφI:Integrable (fun y:Space (k+3)=>‖φ y‖^2):=(hφ.continuous.memLp_of_hasCompactSupport hφS (p:=2)).norm.integrable_sq
  have hfI:Integrable b:=(hf.continuous.memLp_of_hasCompactSupport hfS (p:=2)).norm.integrable_sq
  have hg:Integrable g:=(molecular_potential_energy_integral idx R Z φ ((contDiff_infty.mp hφ) 2) hφS).1.add
    (hφI.const_mul ((n:ℝ)/Q))
  have hG:Integrable G ((volume:Measure (Space (k+3))).prod volume):=hg.mul_prod hfI
  have hGI:Integrable (G ∘ T):=(physical_coordinate_split_measure e).integrable_comp_of_integrable hG
  have hL:Integrable (fun x=>molecularPotential (tagProductIndex e idx) R Z x*‖taggedProductField e t φ f x‖^2):=
    (molecular_potential_energy_integral (tagProductIndex e idx) R Z (taggedProductField e t φ f)
      ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS)).1
  calc
    _≤∫ x,G (T x):=by
      apply integral_mono_ae hL hGI
      apply ae_of_all
      intro x
      change molecularPotential (tagProductIndex e idx) R Z x*‖taggedProductField e t φ f x‖^2≤G (T x)
      rw [tagged_product_potential_split,tagged_product_norm_sq]
      change (molecularPotential idx R Z (T x).1+remoteNuclear R Z (T x).2+remoteRepulsion idx (T x).1 (T x).2)*
        (‖φ (T x).1‖^2*‖f (T x).2‖^2)≤(molecularPotential idx R Z (T x).1*‖φ (T x).1‖^2+
          (n:ℝ)/Q*‖φ (T x).1‖^2)*‖f (T x).2‖^2
      by_cases hy:φ (T x).1=0
      · simp [hy]
      by_cases hz:f (T x).2=0
      · simp [hz]
      have hx:D+Q<‖(T x).2‖:=lt_of_not_ge (fun hh=>hz (hX _ hh))
      have hr:=remote_repulsion_bound idx (T x).1 (T x).2 D Q hQ (hY _ hy) hx
      have hn:=remote_nuclear_nonpositive R Z hZ (T x).2
      calc
        _≤(molecularPotential idx R Z (T x).1+(n:ℝ)/Q)*(‖φ (T x).1‖^2*‖f (T x).2‖^2):=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _=_:=by ring
    _=∫ p,G p ∂(volume:Measure (Space (k+3))).prod volume:= (physical_coordinate_split_measure e).integral_comp T.measurableEmbedding G
    _=(∫ y,g y)*(∫ z,b z):=integral_prod_mul (L:=ℝ) g b
    _=_:=by
      unfold g b
      rw [integral_add (molecular_potential_energy_integral idx R Z φ ((contDiff_infty.mp hφ) 2) hφS).1
        (hφI.const_mul ((n:ℝ)/Q)),integral_const_mul]

def molecularExpectation {d N:ℕ}(idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (f:Space (d+3)→SpinSpace N s)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):ℝ:=
  let u:=compactFreeDom f hf hs
  (⟪(u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))),molecularHamiltonian idx R Z u⟫_ℂ).re

def freeExpectation {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space d→H)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):ℝ:=
  let u:=compactFreeDom f hf hs
  (⟪(u:Lp H 2 (volume:Measure (Space d))),actualFreeKinetic u⟫_ℂ).re

theorem molecular_expectation_split {d N:ℕ}(idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (f:Space (d+3)→SpinSpace N s)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    molecularExpectation idx R Z f hf hs=freeExpectation f hf hs+∫ x,molecularPotential idx R Z x*‖f x‖^2:=
  molecular_energy_split idx R Z f hf hs

theorem tagged_product_free_expectation (e:Fin (k+3+3)≃Fin (k+3)⊕Fin 3)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f):
    freeExpectation (taggedProductField e t φ f) ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2)
      (tagged_product_compact e t φ hφS f hfS)=
    freeExpectation φ ((contDiff_infty.mp hφ) 2) hφS*‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖^2+
      ‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖^2*freeExpectation f ((contDiff_infty.mp hf) 2) hfS:=
  tagged_product_free_energy e t φ hφ hφS f hf hfS

theorem tagged_product_energy_upper (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D Q:ℝ)(hQ:0<Q)(hY:∀ y,φ y≠0→‖y‖≤D)(hX:∀ x,‖x‖≤D+Q→f x=0)
    (hφN:‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖=1)
    (hfN:‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖=1):
    molecularExpectation (tagProductIndex e idx) R Z (taggedProductField e t φ f)
      ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS)≤
      molecularExpectation idx R Z φ ((contDiff_infty.mp hφ) 2) hφS+
      freeExpectation f ((contDiff_infty.mp hf) 2) hfS+(n:ℝ)/Q:=by
  rw [molecular_expectation_split,molecular_expectation_split,tagged_product_free_expectation e t φ hφ hφS f hf hfS,hφN,hfN]
  have huI:(∫ y,‖φ y‖^2)=1:=by
    have h:=l2_norm_sq_physical φ (hφ.continuous.memLp_of_hasCompactSupport hφS)
    change ‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖^2=_ at h
    rw [hφN] at h
    linarith
  have hvI:(∫ x,‖f x‖^2)=1:=by
    have h:=l2_norm_sq_physical f (hf.continuous.memLp_of_hasCompactSupport hfS)
    change ‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖^2=_ at h
    rw [hfN] at h
    linarith
  have h:=tagged_product_potential_upper e idx R Z hZ t φ hφ hφS f hf hfS D Q hQ hY hX
  rw [huI,hvI,mul_one,mul_one] at h
  norm_num
  linarith

end
end ScottKinetic
#print axioms ScottKinetic.molecular_energy_split
#print axioms ScottKinetic.tagged_product_potential_upper
#print axioms ScottKinetic.tagged_product_energy_upper
