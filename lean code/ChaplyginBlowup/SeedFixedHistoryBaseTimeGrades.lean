import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedPreparedPositiveTime
import ChaplyginBlowup.ClosedSlabOrderedCalculus

/-! All finite positive time jets of the physical coefficients on an
already selected seed history, including its two time faces. -/
noncomputable section
open Set
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.base_positiveTimeGrades (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C Qb : ℝ, 0 < C ∧ 0 < Qb ∧
      ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → ∀ {N : ℕ},
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
          {V : ℕ → SoundProfile} {K : Set Space},
          PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
          let U (z : SpaceTime) := soundFibreEquiv (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
          ∀ j, 0 < j → j ≤ b+1 → ∀ t : I,
            SpatialGevreyL2 (fun x => soundSlabTimeJet S U j (t,x)) (C*μ^2) Qb := by
  obtain ⟨C,Qb,hC,hQb,est⟩ := exists_preparedAcoustic_positiveTimeGevrey 5 b hr hM hMt
  refine ⟨C,Qb,hC,hQb,?_⟩
  intro X τ μ hτ hμ hUnit N T I S w φ m a P₂ V K data U j hj hjb t
  obtain ⟨_,_,⟨Z,Y,D,hRead,hZ,hY,hD,_,hTime,hBound⟩,_⟩ := data
  have hT : 0 < T := div_pos hτ hμ
  let Z₀ (z : SpaceTime) := soundRest+Z [] (projIcc 0 T hT.le z.1) z.2
  have eqU : EqOn U Z₀ S := by
    intro z hz
    dsimp only [Z₀]
    rw [projIcc_of_mem hT.le hz.1]
    exact hRead ⟨z.1,hz.1⟩ z.2
  have eqJ : (fun x => soundSlabTimeJet S U j (t,x)) =
      fun x => soundSlabTimeJet S Z₀ j (t,x) := funext fun x =>
    orderedDerivativeWithin_congr_eqOn eqU _ (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [eqJ]
  exact est hT hμ hUnit Z Y D hZ hY hD (fun l => by
    obtain ⟨F,hF,hDt⟩ := hTime l
    exact ⟨F,hF,fun t => hDt t hT.le⟩) hBound j hj hjb t

end ChaplyginBlowup.Seed
