import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedPositiveReciprocalAllTime

/-! All required positive time orders of the physical background sound
speed and its reciprocal retain two Mach powers. The zeroth logarithmic
spatial gradient is taken from the same acoustic base equation. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.sound_coefficient_time_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
      (∀ z ∈ S, c z ∈ Icc ((2:ℝ)⁻¹) 2) ∧ ContDiffOn ℝ ∞ (fun z => (c z)⁻¹) S ∧
      ∀ t : I, SpatialGevreySup (fun x => seedLogSoundGradient c (t,x)) (H*μ^2) D ∧
        ∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) c (t,x)) (H*(μ^2)^(e j)) D ∧
          SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) (fun z => (c z)⁻¹) (t,x)) (H*(μ^2)^(e j)) D := by
  obtain ⟨C₀,D₀,h₀,hd₀,base⟩ := exists_preparedTrace_firstAcoustic_coefficients 5 hr hM hMt
  obtain ⟨Ct,Dt,hCt,hDt,time⟩ := PreparedFiniteSeedHistory.base_positiveTimeGrades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨E,hE,embed⟩ := exists_SpatialGevreySup_of_L2 (F := ℝ)
  let π := WithLp.fstL 2 ℝ ℝ Space
  let Cp := E*(1+8*Dt+(4*Dt)^2*4)*(‖π‖*Ct)
  let H₀ := C₀+Cp
  let D₁ := max D₀ (4*Dt)
  have hp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hH₀ : 0 < H₀ := add_pos_of_pos_of_nonneg h₀ hp
  have hD₁ : 0 < D₁ := hd₀.trans_le (le_max_left _ _)
  obtain ⟨Hi,Di,hHi,hDi,inverse⟩ := exists_positive_reciprocal_time_grades n hH₀.le hD₁ (by norm_num : (1:ℝ) ≤ 2)
  let H := max H₀ Hi
  let D := max D₁ Di
  refine ⟨H,D,hH₀.trans_le (le_max_left _ _),hD₁.trans_le (le_max_left _ _),?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T I S c d e
  have rates := time hτ hμ hu hist
  obtain ⟨_,_,⟨Z,Y,Dw,read,space,rep,rhs,density,dt,gev⟩,_,_,_,smooth,_⟩ := hist
  have hT : 0 < T := div_pos hτ hμ
  have hc : ContDiffOn ℝ ∞ c S := smooth.snd
  have range (z : SpaceTime) (hz : z ∈ S) : c z ∈ Icc ((2:ℝ)⁻¹) 2 := by
    have h := density ⟨z.1,hz.1⟩ z.2
    have pos : 0 < w.ρ z.1 z.2 := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
    constructor
    · exact (inv_le_inv₀ (by norm_num) pos).2 (h.2.trans (by norm_num))
    · change (w.ρ z.1 z.2)⁻¹ ≤ 2
      have inv := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h.1
      norm_num at inv
      exact inv
  have reg := hc.inv (fun z hz => ((by norm_num : (0:ℝ) < 2⁻¹).trans_le (range z hz).1).ne')
  have initial := base hT hμ hu Z Y Dw space rep rhs (fun l => by
    obtain ⟨F,v,g⟩ := dt l
    exact ⟨F,v,fun t => g t hT.le⟩) gev c hc
    (fun t x => congrArg (fun z : AcousticFibre => z.fst) (read t x)) range
    (fun z => w.v z.1 z.2) (fun t x => by
      have h := congrArg (fun z : AcousticFibre => z.snd) (read t x)
      change w.v t x = (0:Space)+(Z [] t x).snd at h
      simpa only [zero_add] using h)
  refine ⟨range,reg,?_⟩
  intro t
  have baseH : C₀ ≤ H₀ := le_add_of_nonneg_right hp
  have epsilon : 0 ≤ μ^2 := sq_nonneg μ
  have allGrades (j : ℕ) (hj : j ≤ n) : SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) c (t,x))
      (H₀*(μ^2)^(e j)) D₁ := by
    by_cases z : j = 0
    · subst j
      simpa only [d,e,List.replicate_zero,orderedDerivativeWithin,if_true,pow_zero,mul_one] using
        spatialGevreySup_mono h₀.le hd₀.le baseH (le_max_left _ _) (initial t).1
    · let W (y : SpaceTime) := soundFibreEquiv (w.v y.1 y.2,(w.ρ y.1 y.2)⁻¹)
      have sw : ContDiffOn ℝ ∞ W S := soundFibreEquiv.contDiff.comp_contDiffOn smooth
      have g := rates j (Nat.pos_of_ne_zero z) (by omega) t
      have sm := soundSlabTimeJet_slice_smooth hT sw j t
      have sharp := embed (mul_nonneg (norm_nonneg π) (mul_nonneg hCt.le epsilon)) hDt.le
        (π.contDiff.comp sm) (g.postcomp sm π)
      have map (x : Space) := orderedDerivativeWithin_map ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
        sw π (d j) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
      rw [show c = π ∘ W from rfl]
      simp_rw [map]
      rw [show E*(1+8*Dt+(4*Dt)^2*4)*(‖π‖*(Ct*μ^2)) = Cp*μ^2 by dsimp only [Cp]; ring] at sharp
      simp only [e,if_neg z,pow_one]
      change SpatialGevreySup (π ∘ (fun x => soundSlabTimeJet S W j (t,x))) (H₀*μ^2) D₁
      exact spatialGevreySup_mono (mul_nonneg hp epsilon)
        (by positivity) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₀.le) epsilon) (le_max_right _ _) sharp
  have other := inverse hT epsilon (pow_le_one₀ hμ.le hu) c hc range t allGrades
  refine ⟨spatialGevreySup_mono (mul_nonneg h₀.le epsilon) hd₀.le
    (mul_le_mul_of_nonneg_right (baseH.trans (le_max_left _ _)) epsilon)
    ((le_max_left _ _).trans (le_max_left _ _)) (initial t).2.1,?_⟩
  intro j hj
  exact ⟨spatialGevreySup_mono (mul_nonneg hH₀.le (pow_nonneg epsilon _)) hD₁.le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg epsilon _)) (le_max_left _ _) (allGrades j hj),
    spatialGevreySup_mono (mul_nonneg hHi.le (pow_nonneg epsilon _)) hDi.le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg epsilon _)) (le_max_right _ _) (other j hj)⟩

end ChaplyginBlowup.Seed
