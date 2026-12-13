import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.ConjugatingWeight
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Identify both original weighted fields, their common compact support and
the exact PDE residual on the closed time interval of the selected seed. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

set_option maxHeartbeats 7500000 in
theorem PreparedFiniteSeedHistory.closed_weighted_finite_fields
    {X τ μ speed A Q At Qt B Rn P r M Mt freq : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hf : 0 < freq) (aw R : ℝ) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let F (z : SpaceTime) := conjugatingWeight aw R z.2 • (soundFibreEquiv (U z)-soundRest)
    let H (z : SpaceTime) := conjugatingWeight aw R z.2 • soundFibreEquiv (E (phaseGraph freq φ z))
    let support := K ∪ Metric.closedBall (0:Space) (2+T)
    IsCompact support ∧ ContDiffOn ℝ ∞ U S ∧ (∀ t ∈ I, ∀ x ∉ support, U (t,x) = (0,1)) ∧
    ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ H S ∧ (∀ t ∈ I, ∀ x ∉ support, F (t,x) = 0) ∧
    (∀ t ∈ I, ∀ x ∉ support, H (t,x) = 0) ∧
    (∀ z ∈ S, soundJetResidual (U z) (fderivWithin ℝ U S z) = (freq⁻¹)^N • E (phaseGraph freq φ z)) := by
  intro T I S W U E F H support
  have hT := div_pos ht hm
  have original := data
  obtain ⟨_,_,_,_,_,_,smW,smφ,_,_,sol,rest,_,_,_,_,_,_,_,_,_,_,_,_,_,compact,regular,cancel⟩ := original
  have residual := closedSoundProfileResidual_eq_normalized hT N (p := Angle.period)
    compact.isClosed smW smφ regular cancel hf.ne'
  rcases residual with ⟨smooth,sE,_,offE,eq⟩
  have physical (z : SpaceTime) (hz : z ∈ S) :
      soundJetResidual (U z) (fderivWithin ℝ U S z) = (freq⁻¹)^N • E (phaseGraph freq φ z) := by
    have actual := eq hz
    change soundJetResidual (U z) (fderivWithin ℝ U S z)-soundJetResidual (W z) (fderivWithin ℝ W S z) = _ at actual
    simpa only [show soundJetResidual (W z) (fderivWithin ℝ W S z) = 0 from sol hz,sub_zero] using actual
  have parentOff (t : ℝ) (h : t ∈ I) (x : Space) (outside : x ∉ support) : U (t,x) = (0,1) := by
    have hk : x ∉ K := fun hx => outside (Or.inl hx)
    have hb : x ∉ Metric.closedBall (0:Space) (2+T) := fun hx => outside (Or.inr hx)
    have large : 2+T < ‖x‖ := lt_of_not_ge (fun h => hb (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
    change W (t,x)+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,x)) = _
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [show V j (phaseGraph freq φ (t,x)) = 0 from (regular j hj).2.2 t h x hk _,smul_zero]),add_zero]
    exact rest t h x large
  have sg : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (smφ.const_smul freq)
  have sf : ContDiffOn ℝ ∞ H S := ((conjugatingWeight_contDiff aw R).comp contDiff_snd).contDiffOn.smul
    (soundFibreEquiv.contDiff.comp_contDiffOn (sE.comp sg (fun _ h => ⟨h,mem_univ _⟩)))
  have off (t : ℝ) (h : t ∈ I) (x : Space) (hx : x ∉ K) : H (t,x) = 0 := by
    dsimp only [H]
    rw [show E (phaseGraph freq φ (t,x)) = 0 from offE t h x hx _,map_zero,smul_zero]
  have sF : ContDiffOn ℝ ∞ F S := ((conjugatingWeight_contDiff aw R).comp contDiff_snd).contDiffOn.smul
    ((soundFibreEquiv.contDiff.comp_contDiffOn smooth).sub contDiffOn_const)
  refine ⟨compact.union (isCompact_closedBall _ _),smooth,parentOff,sF,sf,?_,?_,physical⟩
  · intro t ht x hx
    change conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest) = _
    rw [parentOff t ht x hx,show soundFibreEquiv ((0,1):SoundState) = soundRest from rfl,sub_self,smul_zero]
  · exact fun t ht x hx => off t ht x (fun hk => hx (Or.inl hk))

end ChaplyginBlowup.Seed
