import ChaplyginBlowup.SeedFixedHistoryBaseTimeGrades
import ChaplyginBlowup.SeedPreparedFirstAcousticCoefficients
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The actual background velocity as a spatial Gevrey multiplier, for
all time orders required by a finite profile construction. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.velocity_time_sup_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let v (z : SpaceTime) := w.v z.1 z.2
      ∀ t : Icc (0:ℝ) T, ∀ j ≤ n, SpatialGevreySup
        (fun x => orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) v (t,x))
        (H*μ^(if j = 0 then 1 else 2 : ℕ)) D := by
  obtain ⟨V₀,_,_,Rv,hV₀,_,_,hRv,base⟩ := exists_meanSoundSlab_of_preparedGevrey 5 hr hM hMt
  obtain ⟨C,Rt,hC,hRt,positive⟩ := PreparedFiniteSeedHistory.base_positiveTimeGrades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨E,hE,embed⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let π := WithLp.sndL 2 ℝ ℝ Space
  let a₀ := ‖π‖*V₀
  let a₁ := E*(1+8*Rt+(4*Rt)^2*4)*(‖π‖*C)
  have ha₀ : 0 ≤ a₀ := mul_nonneg (norm_nonneg π) hV₀.le
  have ha₁ : 0 ≤ a₁ := by dsimp only [a₁]; positivity
  let H := 1+a₀+a₁
  let D := max Rv (4*Rt)
  have hH : 0 < H := by dsimp only [H]; linarith
  refine ⟨H,D,hH,hRv.trans_le (le_max_left _ _),?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K data T S v t j hj
  have rates := positive hτ hμ hu data
  obtain ⟨_,_,⟨Z,Y,Dw,read,space,gev,dt,_,time,jets⟩,_,_,_,hW,_⟩ := data
  have hT : 0 < T := div_pos hτ hμ
  by_cases zero : j = 0
  · subst j
    obtain ⟨_,_,_,_,g₀,_,_,_⟩ := base hT hμ Z Y Dw space gev dt (fun l => by
      obtain ⟨F,sm,f⟩ := time l
      exact ⟨F,sm,fun s => f s hT.le⟩) jets
    have repr : w.v t = π ∘ (Z [] t : Space → AcousticFibre) := by
      funext x
      have h := congrArg (fun e : AcousticFibre => e.snd) (read t x)
      change w.v t x = (0:Space)+(Z [] t x).snd at h
      exact h.trans (zero_add _)
    have sm := soundSpatialJets_contDiff _ (fun i x => space i t x) []
    have result := ((g₀ t).1).postcomp sm π
    simp only [List.replicate_zero,orderedDerivativeWithin,if_true,pow_one]
    change SpatialGevreySup (w.v t) (H*μ) D
    rw [repr]
    exact spatialGevreySup_mono (mul_nonneg (norm_nonneg π) (mul_nonneg hV₀.le hμ.le)) hRv.le
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (show a₀ ≤ H by dsimp only [H]; linarith) hμ.le))
      (le_max_left _ _) result
  · let W (z : SpaceTime) := soundFibreEquiv (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    have sm : ContDiffOn ℝ ∞ W S := soundFibreEquiv.contDiff.comp_contDiffOn hW
    have eq : v = π ∘ W := rfl
    have g := rates j (Nat.pos_of_ne_zero zero) (by omega) t
    have smooth := soundSlabTimeJet_slice_smooth hT sm j t
    have lifted := embed (mul_nonneg (norm_nonneg π) (mul_nonneg hC.le (sq_nonneg μ))) hRt.le
      (π.contDiff.comp smooth) (g.postcomp smooth π)
    have readJet (x : Space) := orderedDerivativeWithin_map ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      sm π (List.replicate j ((1,0):SpaceTime)) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [eq]
    simp_rw [readJet]
    have weight : E*(1+8*Rt+(4*Rt)^2*4)*(‖π‖*(C*μ^2)) = a₁*μ^2 := by dsimp only [a₁]; ring
    rw [weight] at lifted
    simp only [if_neg zero]
    exact spatialGevreySup_mono (mul_nonneg ha₁ (sq_nonneg μ)) (mul_nonneg (by norm_num) hRt.le)
      (mul_le_mul_of_nonneg_right (show a₁ ≤ H by dsimp only [H]; linarith) (sq_nonneg μ)) (le_max_right _ _) lifted

end ChaplyginBlowup.Seed
