import ChaplyginBlowup.OuterSeedFirstPacketSpatialBudget
import ChaplyginBlowup.OuterSeedFirstPacketTimeMixedNorms
import ChaplyginBlowup.OuterSeedFirstRayCoefficientTimeBounds

/-! Close the first physical profile's mixed estimate using the original
label amplitude, inverse map, and the actual Eulerian ray coefficient. -/

noncomputable section

open Set MeasureTheory EulerPacketMovingFrame
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev DerivativeWeight

/-- The first two actual profiles and the mixed estimates for the first
profile on the original physical period and with the original cutoff. -/
def FirstOuterPacketMixedBounds {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ)
    (c : SpaceTime → ℝ) (N : ℕ) (aw Rw budget : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let D := ray.data
  let s₀ := leftEndpoint ray.time_pos.le
  let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 period))
  let ball := Metric.closedBall (0:Space) (K*(ℓ/2))
  ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    (hEnd : μ*T ≤ D.time D.H) (a : SpaceTime → Space) (V : ℕ → SoundProfile) (H r A : ℝ),
    let g := geometryActivationWeight geometry hμ hEnd
    FirstOuterPacketLeadingProfilesOn ray c N a V ∧
    (∀ t, 0 < g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧ g s₀ = 1 ∧
    1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    ∀ (t : I) (i : ℕ), i ≤ 2 → ∀ (j : ℕ) (l : List (Fin 3)),
      let u := fun w : SpaceTime × ℝ => (V 1 w).fst
      let J (z : Space × ℝ) := (D.amplitude*g t)⁻¹ • profileMixedJet T u t i j l z
      let F (z : Space × ℝ) := conjugatingWeight aw Rw z.1 • J z
      let cost := μ*H*weight (l.length+j) A r
      (∀ z, ‖J z‖ ≤ cost) ∧ MemLp F 2 ν ∧
        lpNorm F 2 ν ≤ Real.sqrt period*(((volume : Measure Space) ball)^(1/2:ℝ)).toReal*
          ((1+K*(ℓ/2)/Rw)^aw*cost)

theorem FirstOuterPacketMixedBounds.mono_budget
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw d b : ℝ}
    (h : FirstOuterPacketMixedBounds ray hμ c N aw Rw d) (hdb : d ≤ b) :
    FirstOuterPacketMixedBounds ray hμ c N aw Rw b := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog.trans hdb,hJets⟩

private theorem weight_mono {A B r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hAB : A ≤ B) (n : ℕ) :
    weight n A r ≤ weight n B q := by
  have hq := hr.trans hrq
  unfold weight
  gcongr

set_option maxHeartbeats 21500000 in
/-- The actual first profile retains the comparison factor `α*g(t)`
after differentiation. Its closed time grades cost two fixed shifts
and products of the same parent's coefficient bounds. -/
theorem exists_first_packet_closed_mixed_class :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K D rY AY aw Rw Λ : ℝ} {v : SpaceTime → Space}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 < μ),
        0 < ℓ → ℓ ≤ 1 → 0 ≤ K → 1 ≤ D → 1 ≤ rY → 0 ≤ AY →
        0 ≤ aw → 0 < Rw → 1 ≤ Λ → Real.log ℓ⁻¹ ≤ Λ → Real.log D+Real.log rY+AY ≤ Λ →
        (∀ n, 0 < n → ∀ (t : Icc (0:ℝ) (S/μ)) x,
          ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ D*weight n AY rY) →
        FirstOuterRayCoefficientTimeClass ray Λ →
        ∀ {c : SpaceTime → ℝ} {N : ℕ}, FirstOuterPacketSpatialAngleLabelBounds ray hμ.le c N aw Rw Λ →
        FirstOuterPacketMixedBounds ray hμ.le c N aw Rw (C*Λ) := by
  rcases exists_first_packet_two_time_mixed_bounds with ⟨C₀,Cθ,hC₀,hCθ,mixed⟩
  let c₀ := C₀*(2:ℝ)^16
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let QH := 648*Cθ
  let QR := 3+Cθ
  have hQH : 1 ≤ QH := one_le_mul_of_one_le_of_one_le (by norm_num) hCθ
  have hQR : 1 ≤ QR := by dsimp only [QR]; linarith only [hCθ]
  have hqH := Real.log_nonneg hQH
  have hqR := Real.log_nonneg hQR
  refine ⟨Real.log QH+Real.log QR+22+8*c₀,by positivity,?_⟩
  intro μ S ℓ K D rY AY aw Rw Λ v ray hμ hℓ hℓ₁ hK hD hrY hAY haw hRw hΛ hCut hYlog hY bound c N packet
  rcases bound with ⟨B,rC,AC,hB,hrC,hAC,hBC,hb,hv⟩
  rcases packet with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,AL,hLead,hg,hg₀,hH,hr,hAL,hHL,hLabel,_⟩
  let g := geometryActivationWeight geometry hμ.le hEnd
  let A := max AL (max AY AC)
  let A₁ := A+(1+A)
  let A₂ := A₁+(1+A₁)
  let P := Real.exp Λ
  let rStep := max 1 (max (rY*(D*r+2)*Real.exp A) rC)
  let Lcap := 3*Real.exp ((4+4*c₀)*Λ)
  let L₀ := rStep*Real.exp (c₀*(1+A))
  let L₁ := rStep*Real.exp (c₀*(1+A₁))
  let H₁ := max (μ*H) (3*(μ*H)*(B+L₀*B))
  let H₂ := max H₁ (6*H₁*(B+L₁*B))
  let Hout := QH*Real.exp ((11+8*c₀)*Λ)
  let Rout := QR*Real.exp (4*Λ)
  have hA : 0 ≤ A := hAL.trans (le_max_left _ _)
  have hAL' : AL ≤ A := le_max_left _ _
  have hAY' : AY ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAC' : AC ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hAΛ : A ≤ Λ := max_le
    (by linarith only [hHL,Real.log_nonneg hH,Real.log_nonneg hr])
    (max_le (by linarith only [hYlog,Real.log_nonneg hD,Real.log_nonneg hrY])
      (by linarith only [hBC,Real.log_nonneg hB,Real.log_nonneg hrC]))
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hA₂Λ : A₂ ≤ 7*Λ := by dsimp only [A₂,A₁]; linarith only [hΛ,hAΛ]
  have hΛ₀ := zero_le_one.trans hΛ
  have hP : 1 ≤ P := Real.one_le_exp hΛ₀
  have hP₀ := zero_le_one.trans hP
  have cap {x : ℝ} (hx : 1 ≤ x) (h : Real.log x ≤ Λ) : x ≤ P :=
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le hx)).mp h
  have hHP : H ≤ P := cap hH (by linarith only [hHL,Real.log_nonneg hr,hAL])
  have hrP : r ≤ P := cap hr (by linarith only [hHL,Real.log_nonneg hH,hAL])
  have hDP : D ≤ P := cap hD (by linarith only [hYlog,Real.log_nonneg hrY,hAY])
  have hrYP : rY ≤ P := cap hrY (by linarith only [hYlog,Real.log_nonneg hD,hAY])
  have hBP : B ≤ P := cap hB (by linarith only [hBC,Real.log_nonneg hrC,hAC])
  have hrCP : rC ≤ P := cap hrC (by linarith only [hBC,Real.log_nonneg hB,hAC])
  have hCutP : ℓ⁻¹ ≤ P := (Real.log_le_iff_le_exp (inv_pos.mpr hℓ)).mp hCut
  have hPP : 1 ≤ P^2 := one_le_pow₀ hP
  have hRP : rStep ≤ 3*P^4 := by
    have hProd : D*r ≤ P^2 := (mul_le_mul hDP hrP (zero_le_one.trans hr) hP₀).trans_eq (pow_two P).symm
    have hPoly : D*r+2 ≤ 3*P^2 := by linarith only [hProd,hPP]
    have hPhys : rY*(D*r+2)*Real.exp A ≤ 3*P^4 := calc
      _ ≤ P*(3*P^2)*P := mul_le_mul (mul_le_mul hrYP hPoly (by positivity) hP₀)
        (Real.exp_le_exp.mpr hAΛ) (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
    have h₁ : 1 ≤ 3*P^4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hP)
    refine max_le h₁ (max_le hPhys (hrCP.trans ?_))
    have hpow : P ≤ P^4 := by simpa only [pow_one] using pow_le_pow_right₀ hP (by decide : 1 ≤ 4)
    exact hpow.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hRP' : rStep ≤ 3*Real.exp (4*Λ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) from rfl,Real.exp_nat_mul]
    exact hRP
  have hCapL {u : ℝ} (hu : 1+u ≤ 4*Λ) : rStep*Real.exp (c₀*(1+u)) ≤ Lcap := calc
    _ ≤ (3*Real.exp (4*Λ))*Real.exp (c₀*(4*Λ)) :=
      mul_le_mul hRP' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hc₀.le))
        (Real.exp_nonneg _) (by positivity)
    _ = Lcap := by dsimp only [Lcap]; rw [mul_assoc,← Real.exp_add]; congr 2; ring
  have hL₀ : L₀ ≤ Lcap := hCapL (by linarith only [hAΛ,hΛ])
  have hL₁ : L₁ ≤ Lcap := hCapL (by dsimp only [A₁]; linarith only [hAΛ,hΛ])
  have hLcap : 1 ≤ Lcap := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))
  have hSum {L : ℝ} (hL : L ≤ Lcap) : B+L*B ≤ 2*P*Lcap := by
    have hLB := (mul_le_mul_of_nonneg_right hL (zero_le_one.trans hB)).trans
      (mul_le_mul_of_nonneg_left hBP (zero_le_one.trans hLcap))
    have hPL := le_mul_of_one_le_right hP₀ hLcap
    linarith only [hLB,hBP,hPL]
  have h01 : μ*H ≤ μ*6*P^2*Lcap := by
    apply (mul_le_mul_of_nonneg_left hHP hμ.le).trans
    have hP' : P ≤ P^2 := by simpa only [pow_one] using pow_le_pow_right₀ hP (by decide : 1 ≤ 2)
    calc
      _ ≤ μ*P^2 := mul_le_mul_of_nonneg_left hP' hμ.le
      _ ≤ (μ*P^2)*(6*Lcap) := le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (by norm_num) hLcap)
      _ = _ := by ring
  have hH₁ : H₁ ≤ μ*6*P^2*Lcap := by
    refine max_le h01 ?_
    calc
      _ ≤ (3*(μ*P))*(2*P*Lcap) := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHP hμ.le)
        (by norm_num)) (hSum hL₀) (by dsimp only [L₀,rStep]; positivity) (by positivity)
      _ = _ := by ring
  have hH₁₀ : 0 ≤ H₁ := le_max_of_le_left (by positivity)
  have hH₂ : H₂ ≤ μ*72*P^3*Lcap^2 := by
    refine max_le (hH₁.trans ?_) ?_
    · calc
        _ ≤ (μ*6*P^2*Lcap)*(12*P*Lcap) := le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hP) hLcap)
        _ = _ := by ring
    · calc
        _ ≤ (6*(μ*6*P^2*Lcap))*(2*P*Lcap) := mul_le_mul
          (mul_le_mul_of_nonneg_left hH₁ (by norm_num)) (hSum hL₁)
          (by dsimp only [L₁,rStep]; positivity) (by positivity)
        _ = _ := by ring
  have hHead : Cθ*H₂ ≤ μ*Hout := calc
    _ ≤ Cθ*(μ*72*P^3*Lcap^2) := mul_le_mul_of_nonneg_left hH₂ (zero_le_one.trans hCθ)
    _ = μ*Hout := by
      dsimp only [Hout,QH,P,Lcap]
      rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
      rw [show (11+8*c₀)*Λ = (3:ℕ)*Λ+(2:ℕ)*((4+4*c₀)*Λ) by simp only [Nat.cast_ofNat]; ring,
        Real.exp_add]
      ring
  have hrOut : max rStep (Cθ*ℓ⁻¹) ≤ Rout := by
    refine max_le (hRP'.trans (mul_le_mul_of_nonneg_right (by dsimp only [QR]; linarith only [hCθ]) (by positivity))) ?_
    calc
      _ ≤ Cθ*P := mul_le_mul_of_nonneg_left hCutP (zero_le_one.trans hCθ)
      _ ≤ QR*Real.exp (4*Λ) := mul_le_mul (by dsimp only [QR]; linarith) (Real.exp_le_exp.mpr
        (by linarith only [hΛ₀])) hP₀ (zero_le_one.trans hQR)
  have hHout : 1 ≤ Hout := one_le_mul_of_one_le_of_one_le hQH (Real.one_le_exp (by positivity))
  have hrOut' : 1 ≤ Rout := one_le_mul_of_one_le_of_one_le hQR (Real.one_le_exp (by positivity))
  have hLog : Real.log Hout+Real.log Rout+A₂ ≤ (Real.log QH+Real.log QR+22+8*c₀)*Λ := by
    dsimp only [Hout,Rout]
    rw [Real.log_mul (zero_lt_one.trans_le hQH).ne' (Real.exp_pos _).ne',Real.log_exp,
      Real.log_mul (zero_lt_one.trans_le hQR).ne' (Real.exp_pos _).ne',Real.log_exp]
    have h := le_mul_of_one_le_right (add_nonneg hqH hqR) hΛ
    nlinarith only [hA₂Λ,h]
  have hLabel' (n : ℕ) (t : Icc (0:ℝ) (S/μ)) (y : Metric.closedBall (0:Space) ℓ) :=
    (hLabel n t y).trans (mul_le_mul_of_nonneg_left (weight_mono (zero_le_one.trans hr) le_rfl hAL' n)
      (by positivity : 0 ≤ μ*H))
  have hY' (n : ℕ) (hn : 0 < n) (t : Icc (0:ℝ) (S/μ)) (x : Space) :=
    (hY n hn t x).trans (mul_le_mul_of_nonneg_left (weight_mono (zero_le_one.trans hrY) le_rfl hAY' n)
      (zero_le_one.trans hD))
  have hb' := hb.mono (zero_le_one.trans hB) (zero_le_one.trans hrC) le_rfl hAC' le_rfl
  have hv' := hv.mono (zero_le_one.trans hB) (zero_le_one.trans hrC) le_rfl hAC' le_rfl
  have study := mixed ray hμ hℓ hℓ₁ hK hLead g (A := A) (H := μ*H) (r := r) (D := D)
    (rY := rY) (rC := rC) (θ := 1) (Cb := B) (Cv := B) (aw := aw) (R := Rw)
    hA (by positivity) (zero_le_one.trans hr) (zero_le_one.trans hD) (zero_le_one.trans hrY)
    (zero_le_one.trans hrC) zero_lt_one le_rfl (zero_le_one.trans hB) (zero_le_one.trans hB) haw hRw
    hLabel' hY' hb'.bound hv'.bound
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,Hout,Rout,A₂,hLead,hg,hg₀,hHout,hrOut',hA₂,hLog,?_⟩
  intro t i hi j l u J W cost
  have logShift (u : ℝ) : C₀*(1+u)*(2:ℝ)^16 = c₀*(1+u) := by dsimp only [c₀]; ring
  have bounds := study t i hi j l
  simp only [inv_one,one_pow,mul_one,one_mul,logShift] at bounds
  have hrMin : 0 ≤ max rStep (Cθ*ℓ⁻¹) := by
    exact le_max_of_le_left (zero_le_one.trans (le_max_left _ _))
  have hCost : Cθ*H₂*weight (l.length+j) A₂ (max rStep (Cθ*ℓ⁻¹)) ≤ cost :=
    mul_le_mul hHead (weight_mono hrMin hrOut le_rfl _) (by unfold weight; positivity) (by positivity)
  refine ⟨fun z => (bounds.1 z).trans hCost,bounds.2.1,bounds.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hCost (by positivity)

end ChaplyginBlowup.Seed
