import ChaplyginBlowup.OuterSeedFirstRayFrequency
import ChaplyginBlowup.OuterSummationBounds

/-! The actual first outer interval lies within the seed's lifespan.
The three ray comparison costs are paid on the original packet scales. -/

noncomputable section
open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

private theorem first_ray_stretched_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => X^n*Real.exp (-c*X^(1/4:ℝ))) atTop (𝓝 0) := by
  apply (Acoustic.stretched_exponential_dominates_power (r := 1/4) (by norm_num) hc n).congr
  intro X
  rw [Real.rpow_natCast]

/-- The first outer ray window and its three comparison costs at the
scales of the seed and the first layer. -/
def FirstSeedRaySchedule (X Cgeom G K : ℝ) (d : ℕ) : Prop :=
  let A₀ := X^1000
  let β := (X^2)⁻¹
  let ε := (X^500)⁻¹
  let Θ := (4:ℝ)*X^2
  let t₁ := (X^498)⁻¹
  let z := X^(1/4:ℝ)
  let ℓ := Real.exp (-8*z)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  16 ≤ X ∧ 0 < β ∧ β ≤ 1/16 ∧ 0 < ε ∧ ε ≤ 1 ∧ A₀ = 1/ε^2 ∧
  2+(Real.sqrt β)⁻¹+X/Real.sqrt β ≤ Θ ∧
  ε*(X/Real.sqrt β) = t₁ ∧ t₁ ≤ S ∧ S ≤ t₁+ε*Θ⁻¹^60 ∧
  S < 6*t₁ ∧ S ≤ 1 ∧
  ∀ {L E HLabel : ℝ}, 528 ≤ L → 0 ≤ E → E ≤ (X^L)^(-(1/4:ℝ)) →
    0 ≤ HLabel → HLabel ≤ K*X^d →
    Cgeom*(ε*Θ*G^2+E+ℓ*HLabel/ε)*Θ^60 ≤ (X^10)⁻¹

set_option maxHeartbeats 6000000 in
theorem eventually_first_seed_ray_schedule (Cgeom G K : ℝ) (hGeom : 0 ≤ Cgeom)
    (d : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      FirstSeedRaySchedule X Cgeom G K d := by
  let c₁ := (4:ℝ)^61*G^2
  let c₂ := (4:ℝ)^60
  let c₃ := (4:ℝ)^60*K
  have eWindow : ∀ᶠ X : ℝ in atTop, 6*(4:ℝ)^60*(X^623*Real.exp (-(1/2)*X^(1/4:ℝ))) ≤ 1 := by
    have lim := (first_ray_stretched_exp 623 (c := 1/2) (by norm_num)).const_mul (6*(4:ℝ)^60)
    rw [mul_zero] at lim
    exact (lim.eventually_lt_const zero_lt_one).mono fun _ h => h.le
  have eBudget : ∀ᶠ X : ℝ in atTop, Cgeom*(c₁*X^(-(368:ℝ))+c₂*X^(-(2:ℝ))+
      c₃*(X^(d+630)*Real.exp (-8*X^(1/4:ℝ)))) ≤ 1 := by
    have e₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 368)).const_mul c₁
    have e₂ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).const_mul c₂
    have e₃ := (first_ray_stretched_exp (d+630) (c := 8) (by norm_num)).const_mul c₃
    have e := ((e₁.add e₂).add e₃).const_mul Cgeom
    simp only [mul_zero,add_zero] at e
    exact (e.eventually_lt_const zero_lt_one).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (16:ℝ),eWindow,eBudget] with X hx win pay
  unfold FirstSeedRaySchedule
  intro A₀ β ε Θ t₁ z ℓ S
  have X1 : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 16).trans hx
  have Xp := zero_lt_one.trans_le X1
  have Xne := Xp.ne'
  have bpos : 0 < β := inv_pos.mpr (pow_pos Xp _)
  have ep : 0 < ε := inv_pos.mpr (pow_pos Xp _)
  have bsmall : β ≤ 1/16 := by
    rw [one_div]
    change (X^2)⁻¹ ≤ (16:ℝ)⁻¹
    apply inv_anti₀ (by norm_num)
    exact (by norm_num : (16:ℝ) ≤ 16^2).trans (pow_le_pow_left₀ (by norm_num) hx 2)
  have e1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ X1)
  have height : A₀ = 1/ε^2 := by
    dsimp only [A₀,ε]
    rw [inv_pow,one_div,inv_inv,← pow_mul]
  have root : Real.sqrt β = X⁻¹ := by
    change Real.sqrt ((X^2)⁻¹) = X⁻¹
    rw [← inv_pow,Real.sqrt_sq (inv_nonneg.mpr Xp.le)]
  have theta : 2+(Real.sqrt β)⁻¹+X/Real.sqrt β ≤ Θ := by
    rw [root,inv_inv,div_inv_eq_mul,← pow_two]
    change 2+X+X^2 ≤ 4*X^2
    have oneSq := one_le_pow₀ X1 (n := 2)
    have xSq : X ≤ X^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left Xp.le X1
    linarith only [oneSq,xSq]
  have target : ε*(X/Real.sqrt β) = t₁ := by
    rw [root,div_inv_eq_mul,← pow_two]
    dsimp only [ε,t₁]
    rw [show X^500 = X^498*X^2 from pow_add X 498 2, mul_inv_rev]
    rw [mul_right_comm,inv_mul_cancel₀ (pow_ne_zero 2 Xne),one_mul]
  have z4 : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul Xp.le]
    norm_num
  have width0 : outerSlowWidth z 0 = t₁ := by
    change ((z^4)^498)⁻¹ = t₁
    rw [z4]
  have width1 : outerSlowWidth z 1 = X^3*Real.exp (-z/2) := by
    change z^12*Real.exp (-z/2) = _
    rw [show z^12 = (z^4)^3 from pow_mul z 4 3,z4]
  have sFormula : S = t₁+6*X^3*Real.exp (-z/2) := by
    rw [show S = outerSlowWidth z 0+6*outerSlowWidth z 1 from rfl,width0,width1]
    ring
  have tpos : 0 < t₁ := inv_pos.mpr (pow_pos Xp _)
  have tsmall : t₁ ≤ 1/2 := by
    rw [one_div]
    change (X^498)⁻¹ ≤ (2:ℝ)⁻¹
    exact inv_anti₀ (by norm_num) ((by norm_num : (2:ℝ) ≤ 16^1).trans
      ((pow_le_pow_left₀ (by norm_num) hx 1).trans (pow_le_pow_right₀ X1 (by decide))))
  have st : t₁ ≤ S := sFormula ▸ le_add_of_nonneg_right (by positivity)
  have theta1 : 1 ≤ Θ := (by norm_num : (1:ℝ) ≤ 4).trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ X1))
  have tTheta : ε*Θ⁻¹^60 = ((4:ℝ)^60*X^620)⁻¹ := by
    dsimp only [Θ,ε]
    rw [inv_pow,← mul_inv, mul_pow,← pow_mul, mul_left_comm,← pow_add]
  have short : S ≤ t₁+ε*Θ⁻¹^60 := by
    rw [sFormula,tTheta]
    apply add_le_add le_rfl
    have ps : 0 < (4:ℝ)^60*X^620 := by positivity
    rw [← mul_one (((4:ℝ)^60*X^620)⁻¹)]
    apply (le_inv_mul_iff₀ ps).2
    have eq : ((4:ℝ)^60*X^620)*(6*X^3*Real.exp (-z/2)) =
        6*(4:ℝ)^60*(X^623*Real.exp (-(1/2)*X^(1/4:ℝ))) := calc
      _ = 6*(4:ℝ)^60*((X^620*X^3)*Real.exp (-z/2)) := by ring
      _ = _ := by rw [← pow_add]; dsimp only [z]; congr 3; ring
    exact eq.trans_le win
  have tail : ε*Θ⁻¹^60 ≤ t₁ := by
    apply (mul_le_of_le_one_right ep.le (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans theta1))
      (inv_le_one_of_one_le₀ theta1))).trans
    exact inv_anti₀ (pow_pos Xp _) (pow_le_pow_right₀ X1 (by decide))
  have twoT := short.trans (add_le_add le_rfl tail)
  refine ⟨hx,bpos,bsmall,ep,e1,height,theta,target,st,short,by linarith only [twoT,tpos],
    by linarith only [twoT,tsmall],?_⟩
  intro L E HLabel hL E0 hE H0 hH
  have qpow : X^10*Θ^60 = c₂*X^130 := by
    dsimp only [Θ,c₂]
    rw [mul_pow,← pow_mul,mul_left_comm,← pow_add]
  have linear : (X^10*Θ^60)*(ε*Θ*G^2) = c₁*X^(-(368:ℝ)) := calc
    _ = (4:ℝ)^61*G^2*((X^130*X^2)*(X^500)⁻¹) := by
      rw [qpow]; dsimp only [ε,Θ,c₂]; rw [pow_succ (4:ℝ) 60]; ring
    _ = _ := by
      dsimp only [c₁]
      rw [← pow_add,← Real.rpow_natCast X (130+2),← Real.rpow_natCast X 500,
        ← Real.rpow_neg Xp.le,← Real.rpow_add Xp]
      congr 2
      norm_num
  have eShort : E ≤ (X^132)⁻¹ := by
    refine hE.trans ?_
    rw [← Real.rpow_mul Xp.le,← Real.rpow_natCast X 132,← Real.rpow_neg Xp.le]
    exact Real.rpow_le_rpow_of_exponent_le X1 (by linarith only [hL])
  have center : (X^10*Θ^60)*E ≤ c₂*X^(-(2:ℝ)) := calc
    _ ≤ (c₂*X^130)*(X^132)⁻¹ := by
      rw [qpow]
      exact mul_le_mul_of_nonneg_left eShort (by dsimp only [c₂]; positivity)
    _ = _ := by
      rw [mul_assoc,← Real.rpow_natCast X 130,← Real.rpow_natCast X 132,
        ← Real.rpow_neg Xp.le,← Real.rpow_add Xp]
      congr 1
      norm_num
  have labels : (X^10*Θ^60)*(ℓ*HLabel/ε) ≤ c₃*(X^(d+630)*Real.exp (-8*z)) := calc
    _ ≤ (c₂*X^130)*(ℓ*(K*X^d)/ε) := by
      rw [qpow]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (Real.exp_nonneg _)) ep.le) (by dsimp only [c₂]; positivity)
    _ = c₃*((X^d*(X^130*X^500))*ℓ) := by
      dsimp only [ε,c₃]
      rw [div_inv_eq_mul]
      ring
    _ = _ := by rw [← pow_add,← pow_add]
  rw [← mul_one ((X^10)⁻¹)]
  apply (le_inv_mul_iff₀ (pow_pos Xp 10)).2
  calc
    _ = Cgeom*((X^10*Θ^60)*(ε*Θ*G^2)+(X^10*Θ^60)*E+
        (X^10*Θ^60)*(ℓ*HLabel/ε)) := by ring
    _ ≤ Cgeom*(c₁*X^(-(368:ℝ))+c₂*X^(-(2:ℝ))+c₃*(X^(d+630)*Real.exp (-8*z))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add linear.le center) labels) hGeom
    _ ≤ 1 := pay

/-- At the manuscript's selected Mach scale the same schedule holds
for all sufficiently small positive Mach numbers. -/
theorem eventually_first_seed_ray_schedule_at_mach {D : ℝ} (hD : 0 < D)
    (Cgeom G K : ℝ) (hGeom : 0 ≤ Cgeom) (d : ℕ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, FirstSeedRaySchedule (μ^(-1/D)) Cgeom G K d := by
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  exact grow.eventually (eventually_first_seed_ray_schedule Cgeom G K hGeom d)

/-- The first ray window is in the actual seed's closed physical
lifespan under the manuscript's slow-time conversion. -/
theorem FirstSeedRaySchedule.physical_window {X Cgeom G K μ : ℝ} {d : ℕ}
    (h : FirstSeedRaySchedule X Cgeom G K d) (hμ : 0 < μ) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let T := 6*X^(-(498:ℝ))/μ
    0 < S/μ ∧ S/μ < T := by
  intro z S T
  obtain ⟨hX,_,_,_,_,_,_,_,hStart,_,hEnd,_,_⟩ := h
  have hX₀ : 0 < X := (by norm_num : (0:ℝ) < 16).trans_le hX
  have tpos : 0 < (X^498)⁻¹ := inv_pos.mpr (pow_pos hX₀ _)
  refine ⟨div_pos (tpos.trans_le hStart) hμ,?_⟩
  dsimp only [T]
  rw [Real.rpow_neg hX₀.le,Real.rpow_ofNat]
  exact (div_lt_div_iff_of_pos_right hμ).2 hEnd

/-- A fixed logarithmic label budget at the seed frequency gives the
polynomial bound needed in the first ray comparison. -/
theorem firstSeedRay_label_bound_of_log_scale {X : ℝ} (hX : 1 ≤ X)
    (C Rm L : ℝ) {HLabel : ℝ}
    (h : HLabel ≤ Real.exp (C*(1+(1+Rm)*Real.log (X^L)))) :
    HLabel ≤ Real.exp C*X^⌈C*(1+Rm)*L⌉₊ := by
  have hXp := zero_lt_one.trans_le hX
  calc
    _ ≤ Real.exp (C*(1+(1+Rm)*Real.log (X^L))) := h
    _ = Real.exp C*X^(C*(1+Rm)*L) := by
      rw [Real.log_rpow hXp, mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hXp]
      apply congrArg (fun x : ℝ => Real.exp C*Real.exp x)
      ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil _))
        (Real.exp_nonneg _)

end ChaplyginBlowup.Seed
