import HairerCriticalClipped
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set MeasureTheory Filter
open scoped Interval BigOperators Topology
namespace HairerCritical
open HairerObserve

noncomputable def alpha (k : ℝ) := (k-1)/(2*k)
noncomputable def criticalPinning (N : ℕ) (k : ℝ) : Prop :=
  alpha k = 1/(4*((N/2:ℕ):ℝ))

theorem physical_scale_identities {N : ℕ} {k R : ℝ} (hk : 1<k) (hR : 0<R)
    (hc : criticalPinning N k) :
    let A : ℝ := R^(1/(2*k))
    let τ : ℝ := R^(-alpha k)
    let S : ℝ := Real.sqrt R
    let ε : ℝ := R^(-(1/(2*((N/2:ℕ):ℝ))))
    0<A ∧ 0<τ ∧ 0<S ∧ A = τ*S ∧ A^(2*k)=R ∧ τ^2=ε := by
  intro A τ S ε
  have hA : 0<A := by dsimp [A]; positivity
  have ht : 0<τ := by dsimp [τ]; positivity
  have hS : 0<S := by dsimp [S]; positivity
  refine ⟨hA,ht,hS,?_,?_,?_⟩
  · dsimp [A,τ,S]
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hR]
    congr 1
    unfold alpha
    field_simp
    ring
  · dsimp [A]
    rw [← Real.rpow_mul hR.le]
    rw [div_mul_cancel₀ _ (show 2*k≠0 by positivity),Real.rpow_one]
  · dsimp [τ,ε]
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    unfold criticalPinning at hc
    rw [hc]
    congr 1
    ring

/-- The actual physical, undamped Hamiltonian (1) with no scaled quantities
appearing in its equations. -/
structure PhysicalOrbit (N : ℕ) (k : ℝ) where
  q : ℝ→Site N→ℝ
  p : ℝ→Site N→ℝ
  acc : ℝ→Site N→ℝ
  dq : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t
  dp : ∀ t i, HasDerivAt (fun s => p s i) (acc t i) t
  hamilton : ∀ t i, acc t i = -pinning k (q t i)+
    (physicalLeft i (q t)+physicalRight i (q t)-pathDeg N i*q t i)

theorem harmonic_homogeneity (k x A : ℝ) (hA : 0<A) :
    pinning k (A*x) = (A^(2*k-2)*A)*pinning k x := by
  unfold pinning
  rw [abs_mul,abs_of_pos hA,Real.mul_rpow hA.le (abs_nonneg x)]
  ring

theorem left_scale {N : ℕ} (i : Site N) (x : Site N→ℝ) (A : ℝ) :
    physicalLeft i (fun j => A*x j) = A*physicalLeft i x := by unfold physicalLeft; split <;> ring
theorem right_scale {N : ℕ} (i : Site N) (x : Site N→ℝ) (A : ℝ) :
    physicalRight i (fun j => A*x j) = A*physicalRight i x := by unfold physicalRight; split <;> ring

theorem physical_scaled_force {N : ℕ} {k A τ S ε : ℝ}
    (hA : 0<A) (hS : 0<S)
    (hAS : A=τ*S) (hP : A^(2*k)=S^2) (hε : τ^2=ε)
    (x : Site N→ℝ) (i : Site N) :
    (τ/S)*(-pinning k (A*x i)+
      (physicalLeft i (fun j => A*x j)+physicalRight i (fun j=>A*x j)-pathDeg N i*(A*x i))) =
      -pinning k (x i)+ε*(physicalLeft i x+physicalRight i x-pathDeg N i*x i) := by
  rw [harmonic_homogeneity _ _ _ hA,left_scale,right_scale]
  have hp : A^(2*k-2)*A*A=S^2 := by
    rw [mul_assoc,← pow_two,← Real.rpow_natCast,← Real.rpow_add hA]
    rw [show 2*k-2+(↑(2:ℕ):ℝ)=2*k by push_cast; ring,hP]
  have ht : τ/S * (A^(2*k-2)*A)=1 := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hS.ne').mpr
    rw [one_mul]
    apply mul_right_cancel₀ hS.ne'
    calc
      _ = A^(2*k-2)*A*(τ*S) := by ring
      _ = A^(2*k-2)*A*A := by rw [← hAS]
      _ = S*S := hp.trans (pow_two S)
  have ht' : τ/S * A=ε := by
    rw [hAS,div_mul_eq_mul_div,show τ*(τ*S)=τ^2*S by ring,mul_div_cancel_right₀ _ hS.ne',hε]
  calc
    _ = -(τ/S*(A^(2*k-2)*A))*pinning k (x i)+
        (τ/S*A)*(physicalLeft i x+physicalRight i x-pathDeg N i*x i) := by ring
    _ = _ := by rw [ht,ht']; ring

noncomputable def PhysicalOrbit.energy {N : ℕ} {k : ℝ} (o : PhysicalOrbit N k) : ℝ :=
  scaledInitialEnergy k 1 (o.q 0) (o.p 0)

noncomputable def PhysicalOrbit.radius {N : ℕ} {k : ℝ} (o : PhysicalOrbit N k) : ℝ := 1+o.energy

theorem PhysicalOrbit.radius_ge_one {N : ℕ} {k : ℝ} (hk : 1<k) (o : PhysicalOrbit N k) :
    1≤o.radius := by
  unfold radius energy
  have := scaledEnergy_nonnegative k 1 hk zero_le_one (o.q 0) (o.p 0)
  linarith

noncomputable def PhysicalOrbit.scale {N : ℕ} {k : ℝ} (hk : 1<k)
    (hc : criticalPinning N k) (o : PhysicalOrbit N k) :
    ScaledOrbit N k (o.radius^(-(1/(2*((N/2:ℕ):ℝ))))) := by
  let R := o.radius
  let A : ℝ := R^(1/(2*k))
  let τ : ℝ := R^(-alpha k)
  let S := Real.sqrt R
  let ε : ℝ := R^(-(1/(2*((N/2:ℕ):ℝ))))
  have hR : 0<R := zero_lt_one.trans_le (o.radius_ge_one hk)
  have witnesses := physical_scale_identities hk hR hc
  have hA : 0<A := witnesses.1
  have hτ : 0<τ := witnesses.2.1
  have hS : 0<S := witnesses.2.2.1
  have hAS : A=τ*S := witnesses.2.2.2.1
  have hAp : A^(2*k)=R := witnesses.2.2.2.2.1
  have hε : τ^2=ε := witnesses.2.2.2.2.2
  let x (t) (i : Site N) := o.q (τ*t) i / A
  let y (t) (i : Site N) := o.p (τ*t) i / S
  let v (t) (i : Site N) := (τ/S)*o.acc (τ*t) i
  refine ⟨x,y,v,?_,?_,?_,?_⟩
  · intro i
    apply Continuous.div_const
    exact (continuous_iff_continuousAt.2 (fun t => (o.dq t i).continuousAt)).comp (by fun_prop)
  · intro t _ i
    have h := ((o.dq (τ*t) i).comp t ((hasDerivAt_id t).const_mul τ)).div_const A
    dsimp [x,y] at *
    convert h using 1
    rw [hAS]
    field_simp [hS.ne',hτ.ne']
  · intro t _ i
    have h := ((o.dp (τ*t) i).comp t ((hasDerivAt_id t).const_mul τ)).div_const S
    dsimp [y,v] at *
    convert h using 1
    ring
  · intro t _ i
    apply Eventually.of_forall
    intro s
    change (τ/S)*o.acc (τ*s) i = _
    rw [o.hamilton]
    have hs (i : Site N) : o.q (τ*s) i = A*x s i := by
      dsimp [x]
      field_simp [hA.ne']
    have hs' : o.q (τ*s)=(fun i => A*x s i) := funext hs
    rw [hs']
    exact physical_scaled_force hA hS hAS (hAp.trans (Real.sq_sqrt hR.le).symm)
      hε (x s) i

theorem scale_energy_formula {N : ℕ} {k R A τ S ε : ℝ} (hR : 0<R)
    (hA : 0<A) (hS : 0<S) (hτ : 0<τ) (hAS : A=τ*S)
    (hAp : A^(2*k)=R) (hSR : S^2=R) (hε : τ^2=ε)
    (q p : Site N→ℝ) :
    scaledInitialEnergy k ε (fun i => q i/A) (fun i => p i/S) =
      scaledInitialEnergy k 1 q p / R := by
  unfold scaledInitialEnergy
  have hspring : ε/A^2 = R⁻¹ := by
    rw [←hε,hAS,mul_pow,hSR]
    field_simp [hτ.ne',hR.ne']
  have hpin (x : ℝ) : |x/A|^(2*k) = |x|^(2*k)/R := by
    rw [abs_div,abs_of_pos hA,Real.div_rpow (abs_nonneg _) hA.le,hAp]
  rw [add_div,Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [add_div, div_pow, hSR,hpin]
    ring
  · simp_rw [← sub_div,div_pow]
    rw [← Finset.sum_div]
    rw [← mul_div_assoc, mul_div_assoc (ε/2)]
    have hh : ε/2/A^2=(1/2:ℝ)/R := by
      calc
        _ = (ε/A^2)/2 := by ring
        _ = _ := by rw [hspring]; ring
    simp only [div_eq_mul_inv] at hh ⊢
    calc
      _ = (ε * 2⁻¹ * (A^2)⁻¹) * ∑ j : Fin N, (q j.succ - q j.castSucc)^2 := by ring
      _ = _ := by rw [hh,one_mul]; ring

theorem PhysicalOrbit.scale_energy {N : ℕ} {k : ℝ} (hk : 1<k)
    (hc : criticalPinning N k) (o : PhysicalOrbit N k) :
    scaledInitialEnergy k (o.radius^(-(1/(2*((N/2:ℕ):ℝ)))))
      ((o.scale hk hc).x 0) ((o.scale hk hc).y 0) = 1-o.radius⁻¹ := by
  let R := o.radius
  have hR : 0<R := zero_lt_one.trans_le (o.radius_ge_one hk)
  obtain ⟨hA,hτ,hS,hAS,hAp,hε⟩ := physical_scale_identities hk hR hc
  change scaledInitialEnergy k (R^(-(1/(2*((N/2:ℕ):ℝ)))))
      (fun i => o.q (R^(-alpha k)*0) i/R^(1/(2*k)))
      (fun i => o.p (R^(-alpha k)*0) i/Real.sqrt R) = _
  simp only [mul_zero]
  rw [scale_energy_formula hR hA hS hτ hAS hAp (Real.sq_sqrt hR.le) hε]
  have hh : scaledInitialEnergy k 1 (o.q 0) (o.p 0)=R-1 := by
    unfold R radius energy
    ring
  rw [hh]
  change (R-1)/R=1-R⁻¹
  rw [sub_div,div_self hR.ne',one_div]

theorem PhysicalOrbit.physical_bath_velocity {N : ℕ} {k : ℝ} (hk : 1<k)
    (hc : criticalPinning N k) (o : PhysicalOrbit N k) (t : ℝ) (i : Site N) :
    Real.sqrt o.radius * (o.scale hk hc).y t i = o.p (o.radius^(-alpha k)*t) i := by
  change Real.sqrt o.radius * (o.p (o.radius^(-alpha k)*t) i/Real.sqrt o.radius) = _
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (zero_lt_one.trans_le (o.radius_ge_one hk))).ne']

end HairerCritical
