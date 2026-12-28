import OseenActualPiecewiseRegularity
open Real Set
noncomputable section
namespace OseenRecovery

def physicalParams (T γ l0 l r r0 N t θ:ℝ) : Params :=
  polarParams (taper l0 l r r0) (taperSlope l0 l r r0)
    (scheduleA T t) (scheduleD T t) (scheduleB T γ t) (scheduleBp T γ t) N (Real.pi/2) θ

def physicalField (T γ l0 l r r0 N t θ φ:ℝ) : Vec3 :=
  let p := physicalParams T γ l0 l r r0 N t θ
  frameComb θ φ (A p N⁻¹) (B p N⁻¹) (C p N⁻¹)

theorem physicalField_unit (T γ l0 l r r0 N t θ φ:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    vdot (physicalField T γ l0 l r r0 N t θ φ) (physicalField T γ l0 l r r0 N t θ φ)=1 := by
  unfold physicalField
  dsimp only
  rw [frameComb_dots]
  simp only [←pow_two]
  apply physicalFiniteUnit _ N hN
  · change |taper l0 l r r0 θ|≤1
    obtain ⟨h0,h1⟩ := taperBounds l0 l r r0 h1 h2 h3 θ
    rwa [abs_of_nonneg h0]
  · change |scheduleB T γ t|≤5/8
    by_cases ht:0<t
    · exact (schedule_uniform T γ hT.le hγ t ht).2.2.2.2
    · norm_num [scheduleB,le_of_not_gt ht]

theorem physicalBoundary (T γ l0 l r r0 N θ φ:ℝ) :
    physicalField T γ l0 l r r0 N 0 θ φ = eR θ φ := by
  unfold physicalField physicalParams polarParams A B C α D radialComp azimuthComp radialAmp scheduleA scheduleB
  funext i
  simp [frameComb]

theorem physicalOutsideTaper (T γ l0 l r r0 N t θ φ:ℝ) (h:θ≤l0 ∨ r0≤θ)
    (h1:l0<l) (h2:l<r) (h3:r<r0) :
    physicalField T γ l0 l r r0 N t θ φ = eR θ φ := by
  have ht : taper l0 l r r0 θ=0 := by
    rcases h with h|h
    · simp [taper,h]
    · simp [taper,not_le.mpr ((h1.trans (h2.trans h3)).trans_le h),
        not_lt.mpr ((h2.trans h3).le.trans h),not_le.mpr (h3.trans_le h),not_lt.mpr h]
  unfold physicalField physicalParams polarParams A B C α D radialComp azimuthComp radialAmp
  funext i; simp [ht,frameComb]

theorem physicalField_continuous (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (i:Fin 3) :
    Continuous (fun x:ℝ×ℝ×ℝ=>physicalField T γ l0 l r r0 N x.1 x.2.1 x.2.2 i) := by
  have hA := scheduleA_continuous T hT
  have hB := scheduleB_continuous T γ hT hγ
  have hh := taper_continuous l0 l r r0 h1 h2 h3
  simp only [physicalField,physicalParams,polarParams,A,B,C,α,D,radialComp,azimuthComp,radialAmp,frameComb]
  fin_cases i <;> simp [eR,eθ,eφ] <;> fun_prop

theorem B_lt_one_physical (T γ l0 l r r0 N t θ:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) (ht:0<t) :
    |B (physicalParams T γ l0 l r r0 N t θ) N⁻¹|<1 := by
  obtain ⟨hh0,hh1⟩ := taperBounds l0 l r r0 h1 h2 h3 θ
  have hh : |taper l0 l r r0 θ|≤1 := by rwa [abs_of_nonneg hh0]
  have hb := (schedule_uniform T γ hT.le hγ t ht).2.2.2.2
  have hN0 : 0<N := by linarith
  have he : |N⁻¹|≤1/2 := by rw [abs_of_pos (inv_pos.mpr hN0)]; simpa [one_div] using (inv_le_inv₀ hN0 (by norm_num : 0<(2:ℝ))).2 hN
  have hh2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  simp only [B,D,physicalParams,polarParams,abs_mul,abs_pow]
  calc
    _ ≤ (1/2:ℝ)*(1^2*(5/8)*1) := by gcongr; exact Real.abs_sin_le_one _
    _ < _ := by norm_num

theorem actualPhysicalTimeDerivative (T γ l0 l r r0 N t θ φ:ℝ) (i:Fin 3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (ht:0<t) (h32:t≠32) (htT:t≠T) (htγ:t≠T+γ) :
    HasDerivAt (fun x=>physicalField T γ l0 l r r0 N x θ φ i)
      (let p:=physicalParams T γ l0 l r r0 N t θ
       frameComb θ φ (At p N⁻¹) (Bt p N⁻¹) (Ct p N⁻¹) i) t := by
  let p := fun x=>physicalParams T γ l0 l r r0 N x θ
  obtain ⟨ha,hb⟩ := scheduleDerivatives T γ t hT hγ ht h32 htT htγ
  have hα : HasDerivAt (fun x=>α (p x)) (αt (p t)) t := by
    change HasDerivAt (fun x=>taper l0 l r r0 θ*scheduleA T x*Real.cos (N*(θ-Real.pi/2)))
      (taper l0 l r r0 θ*scheduleD T t*Real.cos (N*(θ-Real.pi/2))) t
    exact (ha.const_mul (taper l0 l r r0 θ)).mul_const _
  have hB : HasDerivAt (fun x=>B (p x) N⁻¹) (Bt (p t) N⁻¹) t := by
    change HasDerivAt (fun x=>N⁻¹*(taper l0 l r r0 θ^2*scheduleB T γ x*Real.sin (2*(N*(θ-Real.pi/2)))))
      (N⁻¹*(taper l0 l r r0 θ^2*scheduleBp T γ t*Real.sin (2*(N*(θ-Real.pi/2))))) t
    exact (((hb.const_mul ((taper l0 l r r0 θ)^2)).mul_const _).const_mul N⁻¹)
  have hlt := B_lt_one_physical T γ l0 l r r0 N t θ hT hγ h1 h2 h3 hN ht
  obtain ⟨hA,hC⟩ := ansatz_derivatives hB hα hlt
  exact temporalFrameDerivative hA hB hC i

#print axioms physicalField_unit
#print axioms physicalBoundary
#print axioms physicalOutsideTaper
#print axioms physicalField_continuous
#print axioms actualPhysicalTimeDerivative
end OseenRecovery
