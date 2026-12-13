import ChaplyginBlowup.ClosedSoundNewtonBackground
import ChaplyginBlowup.SoundWeightedQuadratic

/-! A general packet may have a noncompact angular mean. Read its
closed physical representatives from its actual weighted Newton graph. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 9800000 in
theorem exists_preparedPacket_closed_representatives_of_graph {T freq a R G : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (b : ℕ) (base : ScaledSoundCorrectionSpace hT.le hf b) (U : SpaceTime → SoundState) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    carlemanOrderNorm G freq P base ≠ ⊤ →
    ContDiffOn ℝ ∞ U S →
    (∀ t : I, (W base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∃ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) U S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x))) ∧
      (∀ t : I, (W base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) := by
  intro I S P W hFinite hU hRep
  obtain ⟨v,c,Y,_,hv,hc,hSlice,hY,_,_,_,_,hYrep,_,_,_,Pc,Pv⟩ :=
    exists_closedSoundNewtonBackground_of_finiteCarlemanNorm (radius := G) hT hf ha ha' hR b base hFinite
  have actual (t : I) : (W base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    rw [← hY]
    exact hYrep t
  refine ⟨v,c,hv,hc,?_,hSlice,actual,Pc,Pv⟩
  rintro ⟨s,x⟩ hs
  let t : I := ⟨s,hs.1⟩
  let u₀ (z : SpaceTime) := soundFibreEquiv (U z)-soundRest
  have agree (z : SpaceTime) : u₀ z =
      soundPerturbation (fun y => (U y).fst) (fun y => (U y).snd) z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · change (U z).fst-0 = (U z).fst
      rw [sub_zero]
  have same : (fun y => soundPerturbation v c (t,y)) =ᵐ[volume] fun y => u₀ (t,y) := by
    filter_upwards [actual t,hRep t] with y hvy huy
    have hw := (conjugatingWeight_pos a R y).ne'
    apply (smul_right_injective (M := AcousticFibre) hw)
    exact hvy.symm.trans huy
  have hActual : Continuous (fun y => soundPerturbation v c (t,y)) :=
    energyPairMap.continuous.comp (((hSlice t).2.continuous.sub continuous_const).prodMk (hSlice t).1.continuous)
  have hApprox : Continuous (fun y => u₀ (t,y)) :=
    (soundFibreEquiv.continuous.comp (hU.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y : Space => ⟨t.property,mem_univ y⟩))).sub continuous_const
  have hPoint := (congrFun (Measure.eq_of_ae_eq same hActual hApprox) x).trans (agree (t,x))
  apply Prod.ext
  · exact congrArg (fun w : AcousticFibre => w.snd) hPoint
  · exact sub_left_inj.mp (congrArg (fun w : AcousticFibre => w.fst) hPoint)

end ChaplyginBlowup.Acoustic
