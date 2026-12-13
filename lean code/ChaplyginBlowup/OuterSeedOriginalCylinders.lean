import ChaplyginBlowup.OuterSeedClosedOriginalFields
import ChaplyginBlowup.SeedPhaseGraphFromNormal

/-! The two weighted cylinder fields that feed the seed estimate live on
the selected parent and its actual finite profile history. Their closed
traces and the phase derivative constants all refer to this history. -/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 8500000 in
theorem PreparedFiniteSeedHistory.weighted_original_cylinders
    {X τ μ speed A Q At Qt B Rn P r M Mt freq : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hf : 0 < freq) (hB : 0 ≤ B) (hRn : 0 ≤ Rn) (aw R : ℝ) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let F (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 •
      ((W y.1+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j y)-((0,1):SoundState))
    let H (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 • E y
    let support := K ∪ Metric.closedBall (0:Space) (2+T)
    let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    IsCompact support ∧ ContDiffOn ℝ ∞ φ S ∧
    (∀ t : I, ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤
      (1+‖J‖*B)*weight n 0 (1+3*Rn)) ∧
    (∀ V' ∈ ({F,H} : Set SoundProfile), ContDiffOn ℝ ∞ V' Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V' (z,θ)) Angle.period) ∧
      ∀ t ∈ I, ∀ x ∉ support, ∀ θ, V' ((t,x),θ) = 0) ∧
    (∀ z, soundFibreEquiv (F (phaseGraph freq φ z)) =
      conjugatingWeight aw R z.2 • (soundFibreEquiv (U z)-soundRest)) ∧
    ∀ z, soundFibreEquiv (H (phaseGraph freq φ z)) =
      conjugatingWeight aw R z.2 • soundFibreEquiv (E (phaseGraph freq φ z)) := by
  intro T I S Ω W U E F H support J
  have hT := div_pos ht hm
  obtain ⟨_,_,_,_,_,_,sw,sφ,sm,_,_,rest,normal,_,_,_,_,_,_,_,_,_,grade,_,_,compact,regular,cancel⟩ := data
  have coeff := closedSoundProfileResidual_eq_normalized hT N (p := Angle.period)
    compact.isClosed sw sφ regular cancel hf.ne'
  rcases coeff with ⟨_,sE,perE,offE,_⟩
  have sWeight : ContDiff ℝ ∞ (fun y : SpaceTime × ℝ => conjugatingWeight aw R y.1.2) :=
    (conjugatingWeight_contDiff aw R).comp (contDiff_snd.comp contDiff_fst)
  have sU : ContDiffOn ℝ ∞ (fun y : SpaceTime × ℝ =>
      W y.1+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j y) Ω := (sw.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add
    (ContDiffOn.sum (fun j hj => ((regular j hj).1).const_smul ((freq⁻¹)^j)))
  have sF : ContDiffOn ℝ ∞ F Ω := sWeight.contDiffOn.smul (sU.sub contDiffOn_const)
  have sH : ContDiffOn ℝ ∞ H Ω := sWeight.contDiffOn.smul sE
  refine ⟨compact.union (isCompact_closedBall _ _),sφ,?_,?_,?_,?_⟩
  · intro t
    have chain : ContDiff ℝ ∞ (fun x : Space => (((t:ℝ),x) : SpaceTime)) := contDiff_const.prodMk contDiff_id
    have maps : MapsTo (fun x : Space => (((t:ℝ),x) : SpaceTime)) univ S := fun x _ => ⟨t.property,mem_univ x⟩
    exact seedPhaseGraph_positiveJets_of_normal hB hRn
      (contDiffOn_univ.mp (sφ.comp chain.contDiffOn maps)) (contDiffOn_univ.mp (sm.comp chain.contDiffOn maps))
      (fun x => (normal (t,x) ⟨t.property,mem_univ x⟩).1) (grade t).1
  · intro V' member
    rcases (show V'=F ∨ V'=H from member) with rfl | rfl
    · refine ⟨sF,?_,?_⟩
      · intro z hz θ
        have eq : (∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (z,θ+Angle.period)) =
            ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (z,θ) := Finset.sum_congr rfl (fun j hj =>
          congrArg ((freq⁻¹)^j • ·) ((regular j hj).2.1 z hz θ))
        change conjugatingWeight aw R z.2 • ((W z+_)-_) = _
        exact congrArg (fun u : SoundState => conjugatingWeight aw R z.2 • ((W z+u)-((0,1):SoundState))) eq
      · intro t ht x hx θ
        have hk : x ∉ K := fun h => hx (Or.inl h)
        have hb : x ∉ Metric.closedBall (0:Space) (2+T) := fun h => hx (Or.inr h)
        have far : 2+T < ‖x‖ := lt_of_not_ge (fun h => hb (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
        change conjugatingWeight aw R x • ((W (t,x)+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j ((t,x),θ))-(0,1)) = _
        rw [show W (t,x) = (0,1) from rest t ht x far,Finset.sum_eq_zero (fun j hj => by
          rw [(regular j hj).2.2 t ht x hk θ,smul_zero]),add_zero,sub_self,smul_zero]
    · exact ⟨sH,fun z hz θ => congrArg (conjugatingWeight aw R z.2 • ·) (perE z hz θ),
        fun t ht x hx θ => by
          change conjugatingWeight aw R x • E ((t,x),θ) = _
          rw [show E ((t,x),θ) = 0 from offE t ht x (fun h => hx (Or.inl h)) θ,smul_zero]⟩
  · intro z
    change soundFibreEquiv (conjugatingWeight aw R z.2 • (U z-(0,1))) = _
    rw [map_smul,map_sub]
    rfl
  · exact fun z => soundFibreEquiv.map_smul _ _

end ChaplyginBlowup.Seed
