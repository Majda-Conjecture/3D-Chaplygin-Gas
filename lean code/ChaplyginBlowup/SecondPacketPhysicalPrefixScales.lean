import ChaplyginBlowup.SecondPacketLeadingSchedule
import ChaplyginBlowup.SecondPacketActualRelativeSize

/-! The original window, geometry and small-Mach scale pay the primitive
constants of the positive-activation finite profile. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray Helmholtz EulerPacketMovingFrame

set_option maxRecDepth 13500 in
set_option maxHeartbeats 21000000 in
theorem eventually_second_packet_physical_prefix_scales
    (C₀ C Cflow Cnext CH : ℝ) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U R Bflow seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    μ*child.target = (activationTime:ℝ) →
    let T := child.nextPacketStop
    let ℓ := Real.exp (-8*z^2)
    let τ := μ*child.target
    let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
    let P := secondPacketLowCoefficientCap μ z Cnext
    let P₀ := secondPacketHistoryLabelCap μ z Cnext CH
    T ≤ μ⁻¹ → Bflow ≤ Cflow*(1+z^2) →
    ∀ (Kflow : ℝ), 1 ≤ Kflow → Real.log Kflow ≤ Bflow →
    let J := μ*P
    let E := Real.exp (C₀*(1+Γ))
    let Plo := 2+(1+T+T⁻¹)+C+massEstimateConstant+2*J+Kflow+E
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (τ,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    ∀ {hτ : 0 < τ} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
    (∀ t ∈ Icc 0 τ, ‖u 0 t‖ ≤ P₀^34) →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    D.s₀⁻¹ ≤ 2*P₀ → ∀ {Kh : ℝ}, Kh*child.target^2 ≤ 1 →
    let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
    let Jprop := P^2*(560*D.Θ^10/D.ε)
    let InvGap := (1-Kh*(child.target/Real.pi)^2)⁻¹
    1+Bflow+Γ ≤ B*z^2 ∧ 1 ≤ Plo ∧ Real.log Plo ≤ B*z^2 ∧
      secondPacketLeadingLogBase Bflow Γ T P ‖τ⁻¹ • ξ‖ D.Θ D.ε ℓ ≤ B*z^2 ∧
      ∀ x ∈ [T,6*Kflow^3,Peak,J,Jprop,InvGap,2], |x| ≤ Real.exp (B*z^2) := by
  let A := 3+16*(37:ℝ)^3*(1+8*(secondPacketHistoryActionConstant CH+1)*
    (4*secondPacketHistoryActionConstant CH*(secondPacketHistoryActionConstant CH+1)+1))
  let Dg := 2+3*((3:ℝ)^16*Cnext)
  have hAction : 0 ≤ secondPacketHistoryActionConstant CH := by
    unfold secondPacketHistoryActionConstant
    positivity
  have hA : 1 ≤ A := by
    have h : 0 ≤ A-3 := by unfold A; ring_nf; positivity
    linarith only [h]
  let B := 7000+C+massEstimateConstant+C₀*(1+Cnext)+6*Cflow+Cnext
  have hMass := massEstimateConstant_pos
  have hB : 6990 ≤ B := by
    dsimp only [B]
    linarith only [hC,hMass,hFlow,hNext,mul_nonneg hC₀ (show 0 ≤ 1+Cnext by linarith)]
  refine ⟨B,(by norm_num : (1:ℝ) ≤ 6990).trans hB,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_distortion_budget (B := Dg) hA]
    with z hz distortion
  intro μ U R Bflow seedTime absolute budget ζ activationTime child Φ hμ hμ₁ mach window center clock
    T ℓ τ Γ P P₀ time flowCost Kflow hK logK J E Plo m₀ hτ hn ξ u hu past D F F₁ Z Z₁ geometry
    dsInv Kh history Peak Jprop InvGap
  have z₀ := zero_le_one.trans hz
  have zz : 1 ≤ z^2 := one_le_pow₀ hz
  have zle : z ≤ z^2 := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ 2)
  have tPos : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have pPos : 0 ≤ P := by unfold P secondPacketLowCoefficientCap; positivity
  have pLess : P ≤ P₀ := by
    let K := 1+8*(secondPacketHistoryActionConstant CH+1)*
      (4*secondPacketHistoryActionConstant CH*(secondPacketHistoryActionConstant CH+1)+1)
    have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
    change P ≤ 2+P*K+Real.exp z
    linarith only [le_mul_of_one_le_right pPos hK,Real.exp_nonneg z]
  have pLarge : P₀ ≤ Real.exp (z^2) :=
    (second_packet_history_label_cap_growth hz hμ hNext mach CH).2.2.trans distortion
  have pCap := pLess.trans pLarge
  have flow : Bflow ≤ 2*Cflow*z^2 := by nlinarith only [flowCost,mul_le_mul_of_nonneg_left zz hFlow]
  have rpow (x : ℝ) (hx : x ≤ 2) : z^x ≤ z^2 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz hx
  have next : Γ ≤ Cnext*z^2 := by
    have fast : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul z₀]
      norm_num
    exact mul_le_mul_of_nonneg_left ((congrArg id fast).trans_le (rpow _ (by norm_num))) hNext
  have capT : T ≤ Real.exp (z^2) :=
    time.trans (mach.trans (Real.exp_le_exp.mpr
      ((div_le_self (Real.rpow_nonneg z₀ _) (by norm_num)).trans (rpow _ (by norm_num)))))
  have capTimeInv : T⁻¹ ≤ Real.exp (1992*z^2) := by
    have leT : outerSlowWidth z 0 ≤ T := by
      exact (activationTime.property.trans_eq clock.symm).trans ((mul_le_of_le_one_left window.1.le hμ₁).trans
        (window.2.1.le.trans window.2.2.2.2.1.le))
    calc
      _ ≤ (outerSlowWidth z 0)⁻¹ := inv_anti₀ (outerSlowWidth_pos hz 0) leT
      _ = z^1992 := by change (((z^4)^498)⁻¹)⁻¹ = _; rw [inv_inv,← pow_mul]
      _ = Real.exp (1992*Real.log z) := by
        rw [mul_comm (1992:ℝ),Real.exp_mul,Real.exp_log (zero_lt_one.trans_le hz),Real.rpow_ofNat]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz),zle])
  have capK : Kflow ≤ Real.exp (2*Cflow*z^2) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hK)]
    exact Real.exp_le_exp.mpr (logK.trans flow)
  have jPos : 0 ≤ J := mul_nonneg hμ.le pPos
  have capJ : J ≤ Real.exp (z^2) := (mul_le_of_le_one_left pPos hμ₁).trans pCap
  have capE : E ≤ Real.exp ((C₀*(1+Cnext))*z^2) := Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_left (by linarith only [next,zz] : 1+Γ ≤ (1+Cnext)*z^2) hC₀).trans_eq (by ring)
  have hPlo : 1 ≤ Plo := by
    dsimp only [Plo]
    linarith only [tPos.le,inv_nonneg.mpr tPos.le,hC,hMass,jPos,hK,Real.exp_nonneg (C₀*(1+Γ))]
  have bigger {a b : ℝ} (h : a ≤ b) : Real.exp (a*z^2) ≤ Real.exp (b*z^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg z))
  have two : (2:ℝ) ≤ Real.exp (z^2) := by linarith only [zz,Real.add_one_le_exp (z^2)]
  have capConstant {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (x*z^2) := by
    linarith only [le_mul_of_one_le_right hx zz,Real.add_one_le_exp (x*z^2)]
  let B₀ := B-8
  have B₀large : 6900 ≤ B₀ := by dsimp only [B₀]; linarith only [hB]
  have oneBig : Real.exp (z^2) ≤ Real.exp (B₀*z^2) := by
    simpa only [one_mul] using bigger (a := 1) (b := B₀) (by linarith only [B₀large])
  have caplo : ∀ x ∈ [2,1,T,T⁻¹,C,massEstimateConstant,2*J,Kflow,E], x ≤ Real.exp (B₀*z^2) := by
    intro x hx
    have Bsum : 0 ≤ C₀*(1+Cnext) := mul_nonneg hC₀ (by linarith only [hNext])
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact two.trans oneBig
    · exact (le_of_lt one_lt_two).trans (two.trans oneBig)
    · exact capT.trans oneBig
    · exact capTimeInv.trans (bigger (by linarith only [B₀large]))
    · exact (capConstant hC).trans (bigger (by unfold B₀ B; linarith only [hMass,Bsum,hFlow,hNext]))
    · exact (capConstant hMass.le).trans (bigger (by unfold B₀ B; linarith only [hC,Bsum,hFlow,hNext]))
    · have h := mul_le_mul two capJ jPos (Real.exp_nonneg _)
      rw [← Real.exp_add,← two_mul] at h
      exact h.trans (bigger (by linarith only [B₀large]))
    · exact capK.trans (bigger (by unfold B₀ B; linarith only [hC,hMass,Bsum,hFlow,hNext]))
    · exact capE.trans (bigger (by unfold B₀ B; linarith only [hC,hMass,hFlow,hNext]))
  have sumLo : Plo ≤ 9*Real.exp (B₀*z^2) := by
    have h := List.sum_le_sum caplo
    simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,List.length_cons,List.length_nil] at h
    simpa [Plo,add_assoc] using h
  have logPlo : Real.log Plo ≤ B*z^2 := by
    have h := Real.log_le_log (zero_lt_one.trans_le hPlo) sumLo
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
    nlinarith only [h,zz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]
  obtain ⟨_,_,_,_,_,radius,height,_,_,epsEq,_,theta,_,_,_,_,_⟩ := geometry
  have boundMean : ‖τ⁻¹ • ξ‖ ≤ Real.exp (35*z^2) := calc
    _ ≤ P*P₀^34 := center.profile_particles.second_packet_prescribed_mean_bound hμ window hu past
    _ ≤ Real.exp (z^2)*(Real.exp (z^2))^34 :=
      mul_le_mul pCap (pow_le_pow_left₀ (pPos.trans pLess) pLarge 34) (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ',← Real.exp_nat_mul]; norm_num
  have epsLower : Real.exp (-z/2)/2 ≤ D.ε := by
    rw [epsEq]
    exact (second_packet_prescribed_epsilon_bounds (z := z) child.couplingRange).1
  have epsInv : D.ε⁻¹ ≤ 2*Real.exp (z/2) := by
    have h := (inv_le_inv₀ D.epsilon_pos (by positivity : 0 < Real.exp (-z/2)/2)).2 epsLower
    rwa [inv_div,div_eq_mul_inv,← Real.exp_neg,neg_div,neg_neg] at h
  have lead := second_packet_leading_log_base_le_at_scale hz hμ mach tPos.le time hFlow flowCost hNext
    ⟨pPos,pCap⟩ ⟨norm_nonneg _,boundMean⟩ ⟨D.Theta_pos.le,theta⟩ D.epsilon_pos epsInv
  refine ⟨?_,hPlo,logPlo,lead.trans ?_,?_⟩
  · dsimp only [B]
    nlinarith only [flow,next,zz,hC,hMass,hFlow,hNext,
      mul_nonneg hC₀ (show 0 ≤ 1+Cnext by linarith)]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
    dsimp only [B]
    linarith only [hC,hMass,hFlow,mul_nonneg hC₀ (show 0 ≤ 1+Cnext by linarith)]
  have capDet : 6*Kflow^3 ≤ Real.exp ((6+6*Cflow)*z^2) := calc
    _ ≤ Real.exp (6*z^2)*(Real.exp (2*Cflow*z^2))^3 :=
      mul_le_mul (capConstant (by norm_num)) (pow_le_pow_left₀ (zero_le_one.trans hK) capK 3) (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_nat_mul,← Real.exp_add]; norm_num; ring_nf
  have ampScale : D.δ*D.hchild ≤ 1 := by
    rw [radius,height]
    change Real.exp (-8*z^2)*Real.exp (z^2) ≤ 1
    rw [← Real.exp_add,Real.exp_le_one_iff]
    nlinarith only [sq_nonneg z]
  have capPeak : Peak ≤ Real.exp (23*z^2) := calc
    _ = (8*Real.exp 6)*(D.δ*D.hchild)*D.s₀⁻¹ := by dsimp only [Peak]; rw [div_eq_mul_inv]; ring
    _ ≤ (8*Real.exp 6)*1*(2*Real.exp (z^2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ampScale (by positivity))
        (dsInv.trans (mul_le_mul_of_nonneg_left pLarge zero_le_two))
        (inv_nonneg.mpr D.ray_scale_pos.le) (by positivity)
    _ = 16*Real.exp 6*Real.exp (z^2) := by ring
    _ ≤ Real.exp (16*z^2)*Real.exp (6*z^2)*Real.exp (z^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (capConstant (by norm_num)) (Real.exp_le_exp.mpr (by linarith only [zz]))
        (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by simp only [← Real.exp_add]; ring_nf
  have capTheta : D.Θ ≤ Real.exp (16*z^2) := calc
    _ ≤ 4*z^12 := theta
    _ ≤ Real.exp (4*z^2)*(Real.exp (z^2))^12 := by
      have hz' : z ≤ Real.exp (z^2) := by linarith only [zle,Real.add_one_le_exp (z^2)]
      exact mul_le_mul (capConstant (by norm_num)) (pow_le_pow_left₀ z₀ hz' 12) (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_nat_mul,← Real.exp_add]; norm_num; ring_nf
  have capEps : D.ε⁻¹ ≤ Real.exp (2*z^2) := calc
    _ ≤ 2*Real.exp (z/2) := epsInv
    _ ≤ Real.exp (z^2)*Real.exp (z^2) :=
      mul_le_mul two (Real.exp_le_exp.mpr (by linarith only [zle,z₀])) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; ring_nf
  have capProp : Jprop ≤ Real.exp (724*z^2) := calc
    _ = P^2*(560*D.Θ^10*D.ε⁻¹) := by unfold Jprop; rw [div_eq_mul_inv]
    _ ≤ (Real.exp (z^2))^2*(Real.exp (560*z^2)*(Real.exp (16*z^2))^10*Real.exp (2*z^2)) := by
      have h560 := capConstant (show 0 ≤ (560:ℝ) by norm_num)
      have hΘ : 0 ≤ D.Θ := D.Theta_pos.le
      have hε : 0 ≤ D.ε⁻¹ := inv_nonneg.mpr D.epsilon_pos.le
      gcongr
    _ = _ := by simp only [← Real.exp_nat_mul,← Real.exp_add]; norm_num; ring_nf
  have gap := (signed_history_coercivity_inverse_le (K := 1) (L := 0)
    window.1.le history zero_lt_one le_rfl).1
  have capGap : InvGap ≤ 2 := (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) gap).trans_eq (by norm_num)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  have oneB : Real.exp (z^2) ≤ Real.exp (B*z^2) := by
    simpa only [one_mul] using bigger (a := 1) (b := B) (by linarith only [hB])
  rcases hx with eq|eq|eq|eq|eq|eq|eq
  · rw [eq,abs_of_nonneg tPos.le]
    exact capT.trans oneB
  · rw [eq,abs_of_nonneg (by positivity [zero_le_one.trans hK] : 0 ≤ 6*Kflow^3)]
    apply capDet.trans (bigger _)
    dsimp only [B]
    linarith only [hC,hMass,hNext,mul_nonneg hC₀ (show 0 ≤ 1+Cnext by linarith)]
  · rw [eq,abs_of_nonneg (by unfold Peak; positivity [D.delta_nonneg,D.child_nonneg,D.ray_scale_pos])]
    exact capPeak.trans (bigger (by linarith only [hB]))
  · rw [eq,abs_of_nonneg jPos]
    exact capJ.trans oneB
  · rw [eq,abs_of_nonneg (by unfold Jprop; positivity [D.Theta_pos,D.epsilon_pos])]
    exact capProp.trans (bigger (by linarith only [hB]))
  · rw [eq,abs_of_nonneg (by unfold InvGap; exact inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1/2).trans gap))]
    exact capGap.trans (two.trans oneB)
  · rw [eq,abs_of_nonneg zero_le_two]
    exact two.trans oneB

end ChaplyginBlowup.Seed
