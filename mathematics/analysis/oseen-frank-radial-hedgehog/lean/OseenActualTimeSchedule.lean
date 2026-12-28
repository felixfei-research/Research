import OseenActualTerminalSegment
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def scheduleA (T t:ℝ) := if t≤0 then 0 else if t≤32 then firstA T t else if t≤T then middleA T t else 1
def scheduleD (T t:ℝ) := if t≤0 then 0 else if t≤32 then firstD T t else if t≤T then middleD T t else 0
def scheduleB (T γ t:ℝ) := if t≤0 then 0 else if t≤32 then firstB T t else if t≤T then middleB T t else if t≤T+γ then transitionB T γ t else 9/16
def scheduleBp (T γ t:ℝ) := if t≤0 then 0 else if t≤32 then (5/4)*firstA T t*firstD T t else if t≤T then (5/4)*middleA T t*middleD T t else if t≤T+γ then -1/(16*γ) else 0
def schedule (T γ : ℝ) : TimeData := ⟨scheduleA T,scheduleD T,scheduleB T γ,scheduleBp T γ⟩
def scheduleScaled (T γ t:ℝ) := Real.exp (T-t)*flatMean (scheduleA T t) (scheduleD T t) (scheduleB T γ t)

theorem schedule_measurable (T γ : ℝ) : MeasurableTimeData (schedule T γ) := by
  have hfa : Measurable (firstA T) := by change Measurable (fun t=>firstA T t); unfold firstA; fun_prop
  have hfd : Measurable (firstD T) := by change Measurable (fun t=>firstD T t); unfold firstD; fun_prop
  have hfb : Measurable (firstB T) := by change Measurable (fun t=>firstB T t); unfold firstB firstA; fun_prop
  have hma : Measurable (middleA T) := by change Measurable (fun t=>middleA T t); unfold middleA; fun_prop
  have hmd : Measurable (middleD T) := by change Measurable (fun t=>middleD T t); unfold middleD middleA; fun_prop
  have hmb : Measurable (middleB T) := by change Measurable (fun t=>middleB T t); unfold middleB middleA; fun_prop
  have htb : Measurable (transitionB T γ) := by change Measurable (fun t=>transitionB T γ t); unfold transitionB; fun_prop
  constructor
  · unfold schedule scheduleA
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic hfa (Measurable.ite measurableSet_Iic hma measurable_const))
  · unfold schedule scheduleD
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic hfd (Measurable.ite measurableSet_Iic hmd measurable_const))
  · unfold schedule scheduleB
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic hfb
      (Measurable.ite measurableSet_Iic hmb (Measurable.ite measurableSet_Iic htb measurable_const)))
  · unfold schedule scheduleBp
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic ((measurable_const.mul hfa).mul hfd)
      (Measurable.ite measurableSet_Iic ((measurable_const.mul hma).mul hmd) (Measurable.ite measurableSet_Iic measurable_const measurable_const)))

theorem firstBounds (T t : ℝ) (hT:32≤T) (ht:t∈Icc (0:ℝ) 32) :
    0≤firstA T t ∧ firstA T t≤1 ∧ 0≤firstD T t ∧ firstD T t≤1 ∧ 0≤firstB T t ∧ firstB T t≤5/8 := by
  let e := Real.exp ((t-T)/2)
  have he : 0<e := Real.exp_pos _
  have he1 : e≤1 := by dsimp [e]; rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [ht.2,hT])
  have ha0 : 0≤firstA T t := mul_nonneg he.le (div_nonneg ht.1 (by norm_num))
  have ha1 : firstA T t≤1 := by
    change e*(t/32)≤1
    simpa using mul_le_mul he1 (show t/32≤1 by linarith only [ht.2]) (div_nonneg ht.1 (by norm_num)) (by norm_num : 0≤(1:ℝ))
  have hd0 : 0≤firstD T t := mul_nonneg he.le (by linarith only [ht.1])
  have hd1 : firstD T t≤1 := by
    change e*(t/64+1/32)≤1
    simpa using mul_le_mul he1 (show t/64+1/32≤1 by linarith only [ht.2]) (by linarith only [ht.1]) (by norm_num : 0≤(1:ℝ))
  have hb0 : 0≤firstB T t := by unfold firstB; positivity
  have hb1 : firstB T t≤5/8 := by
    have h := pow_le_pow_left₀ ha0 ha1 2
    unfold firstB; linarith only [h]
  exact ⟨ha0,ha1,hd0,hd1,hb0,hb1⟩

theorem middleBounds (T t:ℝ) (ht:t≤T) :
    0≤middleA T t ∧ middleA T t≤1 ∧ 0≤middleD T t ∧ middleD T t≤1 ∧ 0≤middleB T t ∧ middleB T t≤5/8 := by
  have ha0 : 0≤middleA T t := (Real.exp_pos _).le
  have ha1 : middleA T t≤1 := by unfold middleA; rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hd0 : 0≤middleD T t := div_nonneg ha0 (by norm_num)
  have hd1 : middleD T t≤1 := by unfold middleD; linarith only [ha1]
  have hb0 : 0≤middleB T t := by unfold middleB; positivity
  have hb1 : middleB T t≤5/8 := by
    have h := pow_le_pow_left₀ ha0 ha1 2
    unfold middleB; linarith only [h]
  exact ⟨ha0,ha1,hd0,hd1,hb0,hb1⟩

def scheduleBound (γ : ℝ) := max 2 |1/(16*γ)|

theorem schedule_uniform (T γ : ℝ) (hT:32≤T) (hγ:0<γ) (t:ℝ) (ht:0<t) :
    |scheduleA T t|≤scheduleBound γ ∧ |scheduleD T t|≤scheduleBound γ ∧
    |scheduleB T γ t|≤scheduleBound γ ∧ |scheduleBp T γ t|≤scheduleBound γ ∧ |scheduleB T γ t|≤5/8 := by
  have hk2 : 2≤scheduleBound γ := le_max_left _ _
  have hk1 : 1≤scheduleBound γ := (by norm_num : (1:ℝ)≤2).trans hk2
  have hk5 : 5/8≤scheduleBound γ := (by norm_num : (5/8:ℝ)≤2).trans hk2
  have hconst : ∀ a d:ℝ,0≤a→a≤1→0≤d→d≤1→ |(5/4)*a*d|≤scheduleBound γ := by
    intro a d ha ha1 hd hd1
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul ha1 hd1 hd (by norm_num : 0≤(1:ℝ))
    nlinarith only [h,hk2]
  by_cases h32 : t≤32
  · obtain ⟨ha0,ha1,hd0,hd1,hb0,hb1⟩ := firstBounds T t hT ⟨ht.le,h32⟩
    simp only [scheduleA,scheduleD,scheduleB,scheduleBp,not_le.mpr ht,if_false,h32,if_true]
    rw [abs_of_nonneg ha0,abs_of_nonneg hd0,abs_of_nonneg hb0]
    exact ⟨ha1.trans hk1,hd1.trans hk1,hb1.trans hk5,hconst _ _ ha0 ha1 hd0 hd1,hb1⟩
  · by_cases hTt : t≤T
    · obtain ⟨ha0,ha1,hd0,hd1,hb0,hb1⟩ := middleBounds T t hTt
      simp only [scheduleA,scheduleD,scheduleB,scheduleBp,not_le.mpr ht,if_false,h32,hTt,if_true]
      rw [abs_of_nonneg ha0,abs_of_nonneg hd0,abs_of_nonneg hb0]
      exact ⟨ha1.trans hk1,hd1.trans hk1,hb1.trans hk5,hconst _ _ ha0 ha1 hd0 hd1,hb1⟩
    · by_cases hTγ : t≤T+γ
      · have hb := transitionB_bounds T γ t hγ ⟨le_of_lt (lt_of_not_ge hTt),hTγ⟩
        have hb0:0≤transitionB T γ t := by linarith only [hb.1]
        simp only [scheduleA,scheduleD,scheduleB,scheduleBp,not_le.mpr ht,if_false,h32,hTt,hTγ,if_true,abs_one,abs_zero]
        rw [abs_of_nonneg hb0,neg_div,abs_neg]
        exact ⟨hk1,by linarith only [hk2],hb.2.trans hk5,le_max_right _ _,hb.2⟩
      · simp only [scheduleA,scheduleD,scheduleB,scheduleBp,not_le.mpr ht,if_false,h32,hTt,hTγ,abs_one,abs_zero]
        rw [abs_of_nonneg (by norm_num : 0≤(9/16:ℝ))]
        exact ⟨hk1,by linarith only [hk2],by linarith only [hk2],by linarith only [hk2],by norm_num⟩

theorem scheduleScaled_integrable (T γ : ℝ) (hT:32≤T) (hγ:0<γ) :
    IntegrableOn (scheduleScaled T γ) (Ioi (0:ℝ)) volume := by
  have hf := weightedFlatIntegrable (schedule T γ) (scheduleBound γ) (by unfold scheduleBound; positivity)
    (schedule_measurable T γ) (fun t ht=>by
      obtain ⟨ha,hd,hb,_,_⟩:=schedule_uniform T γ hT hγ t ht
      exact ⟨ha,hd,hb⟩)
  have h := hf.const_mul (Real.exp T)
  have he : scheduleScaled T γ = (fun t=>Real.exp T*(timeWeight t*flatMean ((schedule T γ).a t) ((schedule T γ).d t) ((schedule T γ).b t))) := by
    funext t
    unfold scheduleScaled timeWeight schedule
    rw [sub_eq_add_neg,Real.exp_add]
    ring
  rwa [he]

theorem scaledScheduleIdentity (T γ:ℝ) :
    (∫ t in Ioi (0:ℝ),scheduleScaled T γ t)=Real.exp T*flatJ (schedule T γ) := by
  have he : scheduleScaled T γ = (fun t=>Real.exp T*(timeWeight t*flatMean ((schedule T γ).a t) ((schedule T γ).d t) ((schedule T γ).b t))) := by
    funext t; unfold scheduleScaled timeWeight schedule; rw [sub_eq_add_neg,Real.exp_add]; ring
  unfold flatJ timeIntegral
  rw [he,MeasureTheory.integral_const_mul]

theorem splitScheduleIntegral (T γ : ℝ) (hT:32≤T) (hγ:0<γ) :
    (∫ t in Ioi (0:ℝ),scheduleScaled T γ t) =
      (∫ t in 0..32,firstScaledIntegrand T t)+(∫ t in 32..T,middleScaledIntegrand T t)+
      (∫ t in T..T+γ,transitionScaled T γ t)+(∫ t in Ioi (T+γ),lastScaled T t) := by
  let f := scheduleScaled T γ
  have hi := scheduleScaled_integrable T γ hT hγ
  have hTγ : T≤T+γ := by linarith
  have hdis (a b:ℝ) : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy)
  have hsplit (a b:ℝ) (ha:0≤a) (hab:a≤b) :
      (∫ t in Ioi a,f t)=(∫ t in Ioc a b,f t)+(∫ t in Ioi b,f t) := by
    have hs : Ioc a b⊆Ioi (0:ℝ) := fun _ hx=>ha.trans_lt hx.1
    have ht : Ioi b⊆Ioi (0:ℝ) := fun _ hx=>(ha.trans hab).trans_lt hx
    have h := setIntegral_union (hdis a b) measurableSet_Ioi (hi.mono_set hs) (hi.mono_set ht)
    rwa [Ioc_union_Ioi_eq_Ioi hab] at h
  have h1 := hsplit 0 32 le_rfl (by norm_num)
  have h2 := hsplit 32 T (by norm_num) hT
  have h3 := hsplit T (T+γ) (by linarith) hTγ
  have he1 : (∫ t in Ioc (0:ℝ) 32,f t)=∫ t in 0..32,firstScaledIntegrand T t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [f,scheduleScaled,scheduleA,scheduleD,scheduleB,not_le.mpr ht.1,ht.2,firstScaledIntegrand]
  have he2 : (∫ t in Ioc 32 T,f t)=∫ t in 32..T,middleScaledIntegrand T t := by
    rw [intervalIntegral.integral_of_le hT]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0<t := lt_trans (by norm_num) ht.1
    simp [f,scheduleScaled,scheduleA,scheduleD,scheduleB,not_le.mpr ht0,not_le.mpr ht.1,ht.2,middleScaledIntegrand]
  have he3 : (∫ t in Ioc T (T+γ),f t)=∫ t in T..T+γ,transitionScaled T γ t := by
    rw [intervalIntegral.integral_of_le hTγ]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0<t := (by linarith : 0≤T).trans_lt ht.1
    have ht32 : 32<t := hT.trans_lt ht.1
    simp [f,scheduleScaled,scheduleA,scheduleD,scheduleB,not_le.mpr ht0,not_le.mpr ht32,not_le.mpr ht.1,ht.2,transitionScaled]
  have he4 : (∫ t in Ioi (T+γ),f t)=∫ t in Ioi (T+γ),lastScaled T t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have htT : T<t := hTγ.trans_lt ht
    have ht32 : 32<t := hT.trans_lt htT
    have ht0 : 0<t := lt_trans (by norm_num) ht32
    simp [f,scheduleScaled,scheduleA,scheduleD,scheduleB,not_le.mpr ht0,not_le.mpr ht32,not_le.mpr htT,not_le.mpr (show T+γ<t from ht),lastScaled]
  change (∫ t in Ioi (0:ℝ),f t)=_
  rw [h1,h2,h3,he1,he2,he3,he4]
  ring

theorem actualNegativeSchedule
    (hmid:∀ a:ℝ,0≤a→a≤1→flatMean a (a/2) (5*a^2/8)≤-(7/16)*a^4+middleC*a^6)
    (hlast:flatMean 1 0 (9/16)<13/50) :
    ∃ T γ:ℝ,32<T ∧ 0<γ ∧ flatJ (schedule T γ)<0 := by
  let T := 32+2*Real.log 1000
  let γ := 1/(20*(flatBound 1+1))
  have hT:32<T := by dsimp [T]; linarith only [Real.log_pos (by norm_num : (1:ℝ)<1000)]
  have hγ:0<γ := by dsimp [γ,flatBound]; norm_num
  have he1 : Real.exp ((32-T)/2)=1/1000 := by
    have h : (32-T)/2=-(Real.log 1000) := by dsimp [T]; ring
    rw [h,Real.exp_neg,Real.exp_log (by norm_num : 0<(1000:ℝ))]
    norm_num
  have he2 : Real.exp (32-T)=1/1000000 := by
    have h : 32-T=(32-T)/2+(32-T)/2 := by ring
    rw [h,Real.exp_add,he1]; norm_num
  have hs : 2*Real.exp ((32-T)/2)≤1 := by rw [he1]; norm_num
  have h1:=firstScaledIntegralUpper T hs
  have h2:=middleScaledIntegralUpper T hT.le hmid
  have h3:=transitionScaledIntegralUpper T γ hγ
  have h4:=lastScaledIntegralUpper T γ hγ.le hlast
  have hsmall : flatBound 1*γ≤1/20 := by
    dsimp [γ,flatBound]; norm_num
  have he := splitScheduleIntegral T γ hT.le hγ
  rw [scaledScheduleIdentity] at he
  have hneg : Real.exp T*flatJ (schedule T γ)<0 := by
    rw [he2] at h1 h2
    linarith only [he,h1,h2,h3,h4,hsmall]
  exact ⟨T,γ,hT,hγ,neg_of_mul_neg_right hneg (Real.exp_pos T).le⟩

#print axioms schedule_uniform
#print axioms splitScheduleIntegral
#print axioms actualNegativeSchedule
end OseenRecovery
