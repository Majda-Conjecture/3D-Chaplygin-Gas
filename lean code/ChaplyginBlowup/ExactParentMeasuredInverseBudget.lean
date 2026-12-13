import ChaplyginBlowup.SeedClosedBackgroundSobolevCost
import ChaplyginBlowup.SeedPhysicalStateDerivativeClass

/-! Apply the exact parent's weighted derivative class to its own
unweighted Sobolev paths. The low inverse cost is fixed before the
number of profile levels, while the high estimate uses Lemma 3.4. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight TimeSobolev

private theorem zero_spatialTraceSize_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : ℝ) (k : ℕ) :
    ‖spatialSobolevTraceSize (0 : List Space → Trace T (HilbertSpatialL2 E)) k‖ = 0 := by
  have h := spatialSobolevTraceSize_le_of_wordBounds k
    (0 : List Space → Trace T (HilbertSpatialL2 E)) (M := 0) le_rfl (by simp)
  exact le_antisymm (h.trans_eq (mul_zero _)) (norm_nonneg _)

set_option maxHeartbeats 11000000 in
/-- The zeroth closed-time weighted spatial arrays of the actual
background suffice for the inverse's low and all-order norm budgets. -/
theorem exists_measured_inverse_sobolev_cost_of_spatial (bLin : ℕ) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 < C₁ ∧ ∀ {T a R B H r A : ℝ} {u : Flow},
      (hT : 0 < T) → (ha : 0 ≤ a) → 1 ≤ H → 1 ≤ r → 0 ≤ A →
      Real.log H+Real.log r+A ≤ B →
      (∀ t : Icc (0:ℝ) T, WeightedSpatialJets a R A r H (fun x => flowSoundField u (t,x))) →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹))
        (Icc 0 T ×ˢ (univ : Set Space)) →
      ∀ Bg : List Space → Trace T EnergySpace,
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) →
      (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField u (t,x)) →
      weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ Real.exp (C₀*(1+B)) ∧
        ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
          let D := (2*r)^2*Real.exp (C₁*(1+A)*3^16*(θ⁻¹)^15)
          ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
            (1+Sobolev.angularFourierFactor*H*D)*weight m (A+θ*(1+A)) (2*r) := by
  obtain ⟨C₁,hC₁,shift⟩ := exists_exact_parent_manuscript_sobolev_cost
  let k := bLin+4
  let c := ((k:ℝ)^16)+k+1
  let F := (k.factorial:ℝ)^2
  let c₀ := Real.log 2+(k:ℝ)*Real.log 2+Real.log F
  have hk₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hc : 1 ≤ c := le_add_of_nonneg_left (add_nonneg (pow_nonneg hk₀ _) hk₀)
  have hF : 1 ≤ F := by
    dsimp only [F]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
  have hF₀ := zero_lt_one.trans_le hF
  have hc₀ : 0 ≤ c₀ := by
    dsimp only [c₀]
    exact add_nonneg (add_nonneg (Real.log_nonneg one_le_two)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))) (Real.log_nonneg hF)
  refine ⟨c+c₀,C₁,hc.trans (le_add_of_nonneg_right hc₀),hC₁,?_⟩
  intro T a R B H r A u hT ha hH hr hA hB jets smooth Bg weak rep
  have hr₂ : 1 ≤ 2*r := one_le_mul_of_one_le_of_one_le one_le_two hr
  have hS : ContDiffOn ℝ ∞ (flowSoundField u) (Icc 0 T ×ˢ (univ : Set Space)) :=
    energyPairMap.contDiff.comp_contDiffOn ((smooth.snd.sub contDiffOn_const).prodMk smooth.fst)
  have bound (m : ℕ) : ‖spatialSobolevTraceSize Bg m‖ ≤ H*weight m A (2*r) := by
    have slices (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => flowSoundField u (t,x)) :=
      contDiffOn_univ.mp (hS.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨t.property,mem_univ _⟩))
    exact WeightedSpatialJets.spatialTraceSize_le ha hA hr (zero_le_one.trans hH)
      (flowSoundField u) Bg slices jets weak rep m
  refine ⟨?_,?_⟩
  swap
  · intro θ hθ hθ₁
    exact shift hA hr (zero_le_one.trans hH) hθ hθ₁ Bg bound
  have logH := Real.log_nonneg hH
  have logr := Real.log_nonneg hr
  have B₀ := (add_nonneg (add_nonneg logH logr) hA).trans hB
  let w := H*weight k A (2*r)
  have hw₀ : 1 ≤ w := by
    apply one_le_mul_of_one_le_of_one_le hH
    simpa only [weight,pow_zero,Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,mul_one,one_pow,zero_pow (by decide : (16:ℕ) ≠ 0),
      mul_zero,Real.exp_zero] using
      weight_mono_order hA hr₂ (Nat.zero_le k)
  have wPos := zero_lt_one.trans_le hw₀
  have hKle : (k:ℝ) ≤ c := (le_add_of_nonneg_left (pow_nonneg hk₀ 16)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hAle : (k:ℝ)^16 ≤ c := (le_add_of_nonneg_right hk₀).trans
    (le_add_of_nonneg_right zero_le_one)
  have hwLog : Real.log (2*w) ≤ (c+c₀)*(1+B) := by
    have hSum : Real.log H+(k:ℝ)*Real.log r+A*(k:ℝ)^16 ≤ c*B := by
      calc
        _ ≤ c*Real.log H+c*Real.log r+c*A := add_le_add (add_le_add
          (le_mul_of_one_le_left logH hc) (mul_le_mul_of_nonneg_right hKle logr))
          (by simpa only [mul_comm A] using mul_le_mul_of_nonneg_right hAle hA)
        _ = c*(Real.log H+Real.log r+A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (zero_le_one.trans hc)
    have hr₀ := zero_lt_one.trans_le hr
    have h2r : ((2:ℝ)*r) ≠ 0 := mul_ne_zero (by norm_num) hr₀.ne'
    have hp : (2*r)^k ≠ 0 := pow_ne_zero k h2r
    have hPart : (2*r)^k*(k.factorial:ℝ)^2 ≠ 0 := mul_ne_zero hp hF₀.ne'
    have eq : Real.log (2*w) = c₀+(Real.log H+(k:ℝ)*Real.log r+A*(k:ℝ)^16) := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) wPos.ne']
      dsimp only [w,weight,c₀,F]
      rw [Real.log_mul (zero_lt_one.trans_le hH).ne' (mul_ne_zero hPart (Real.exp_pos _).ne'),
        Real.log_mul hPart (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hp hF₀.ne']
      simp only [F,Real.log_pow]
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr₀.ne']
      ring
    rw [eq]
    exact (add_le_add (le_refl c₀) hSum).trans (by
      have h := mul_nonneg hc₀ B₀
      nlinarith only [h,hc])
  have hw : 2*w ≤ Real.exp ((c+c₀)*(1+B)) :=
    (Real.log_le_iff_le_exp (mul_pos zero_lt_two wPos)).mp hwLog
  rw [weightedInverseBackgroundSobolevNorm,zero_spatialTraceSize_norm,zero_spatialTraceSize_norm,
    add_zero,add_zero]
  exact (add_le_add (le_refl 1) (bound k)).trans ((by linarith only [hw₀] : 1+w ≤ 2*w).trans hw)

theorem WeightedSeedStateClass.measured_inverse_sobolev_cost (bLin : ℕ) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 < C₁ ∧ ∀ {T a R B : ℝ} {u : Flow},
      (hT : 0 < T) → (ha : 0 ≤ a) → WeightedSeedStateClass u T a R B →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹))
        (Icc 0 T ×ˢ (univ : Set Space)) →
      ∀ Bg : List Space → Trace T EnergySpace,
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) →
      (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField u (t,x)) →
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ B ∧
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ Real.exp (C₀*(1+B)) ∧
        ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
          let D := (2*r)^2*Real.exp (C₁*(1+A)*3^16*(θ⁻¹)^15)
          ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
            (1+Sobolev.angularFourierFactor*H*D)*weight m (A+θ*(1+A)) (2*r) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,measured⟩ := exists_measured_inverse_sobolev_cost_of_spatial bLin
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T a R B u hT ha state smooth Bg weak rep
  obtain ⟨H,r,A,hH,hr,hA,hB,data⟩ := state.physical_state_time_jets hT smooth
  have jets (t : Icc (0:ℝ) T) : WeightedSpatialJets a R A r H (fun x => flowSoundField u (t,x)) := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero] using data 0 t
  exact ⟨H,r,A,hH,hr,hA,hB,measured hT ha hH hr hA hB jets smooth Bg weak rep⟩

end ChaplyginBlowup.Seed
