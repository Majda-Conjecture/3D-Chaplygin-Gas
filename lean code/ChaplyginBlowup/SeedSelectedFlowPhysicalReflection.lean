import ChaplyginBlowup.SeedActualFiniteProfileCone
import ChaplyginBlowup.SeedRayGeometryReflection
import ChaplyginBlowup.SeedPreparedSpatialConeCoefficient
import ChaplyginBlowup.SoundProfileReflection

/-! Read off the closed endpoint parity of the very flow and phase used in
the seed. Their speed and first coefficient bounds also serve the zero-data
mean uniqueness argument. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction NNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxHeartbeats 2000000 in
theorem PreparedFiniteSeedHistory.selected_flow_reflection
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a X Y : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ContinuousOn X S → (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ x, X (0,x) = x) → (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (w.v t (X (t,x))) I t) →
    (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) →
    (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
    (∀ t ∈ I, ∀ x, X (t,-x) = -X (t,x) ∧ Y (t,-x) = -Y (t,x)) ∧
    (∀ z ∈ S, W (soundSpaceReflect z) = soundStateReflect (W z) ∧
      φ (soundSpaceReflect z) = -φ z ∧ m (soundSpaceReflect z) = m z) ∧
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ (∀ z ∈ O, ‖(W z).fst‖+|(W z).snd| ≤ C) ∧
      ∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (soundFibreEquiv ∘ W) z (0,axis i)‖ ≤ D := by
  intro T I S O W sx inv init ode phaseSym sym
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨_,_,⟨Z,_,_,read,space,_⟩,_,_,_,sw,sφ,_,_,_,_,phase,_⟩ := data
  have hs (x : Space) : ContinuousOn (fun t => W (t,x)) I :=
    sw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,mem_univ x⟩)
  have base (t : ℝ) (ht : t ∈ I) (x : Space) : W (t,-x) = soundStateReflect (W (t,x)) := by
    apply EqOn.of_subset_closure (s := Ico 0 T) (t := I) _ (hs (-x))
      (soundStateReflect.continuous.comp_continuousOn (hs x)) Ico_subset_Icc_self
      (by change Icc (0:ℝ) T ⊆ closure (Ico 0 T); rw [closure_Ico hT.ne]) ht
    intro s h
    exact Prod.ext ((sym s h).1 x) (congrArg Inv.inv ((sym s h).2 x))
  let C := WithLp.sndL 2 ℝ ℝ Space
  obtain ⟨G,rep⟩ := exists_projected_smoothTimeField_of_acoustic_jets Z C space
  have hv (t : I) : w.v t = (G.field t : Space → Space) := by
    funext x
    rw [rep]
    have e := congrArg (fun y : AcousticFibre => y.snd) (read t x)
    change w.v t x = 0+(Z [] t x).snd at e
    simpa only [C,WithLp.sndL_apply,zero_add] using e
  have lip (t : ℝ) (ht : t ∈ I) : LipschitzWith ‖G.derivative.field‖₊ (w.v t) := by
    rw [hv ⟨t,ht⟩]
    apply lipschitzWith_of_nnnorm_fderiv_le ((G.smooth ⟨t,ht⟩).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (G.field ⟨t,ht⟩ : Space → Space) x‖ ≤ ‖G.derivative.field‖
    rw [← G.derivativeField_eq]
    exact ((G.derivative.field ⟨t,ht⟩).norm_coe_le_norm x).trans (G.derivative.field.norm_coe_le_norm _)
  have odd := particleFlow_odd_of_odd (T := T) (X := X) (v := fun z => w.v z.1 z.2)
    lip sx init ode (fun t ht x => congrArg Prod.fst (base t ht x))
  have along (t : ℝ) (ht : t ∈ I) (x : Space) : φ (t,X (t,x)) = ⟪axis 0,x⟫ := by
    rw [phaseSym (t,X (t,x)) ⟨ht,mem_univ _⟩,(inv t x).1]
  have reflected := transportedPhase_reflection (axis 0) sφ odd inv along
  refine ⟨fun t ht x => ⟨odd t ht x,(reflected t ht x).1⟩,?_,
    2*(‖soundRest‖+‖Z []‖),∑ i : Fin 3, ‖Z [i]‖,by positivity,by positivity,?_,
    preparedTrace_spatialConeCoefficient Z sw read space⟩
  · rintro ⟨t,x⟩ hz
    exact ⟨base t hz.1 x,(reflected t hz.1 x).2.1,
      (phase (t,-x) ⟨hz.1,mem_univ _⟩).1.trans ((reflected t hz.1 x).2.2.trans (phase (t,x) hz).1.symm)⟩
  · intro z hz
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    let u := soundFibreEquiv (W z)
    have hn : ‖u‖ ≤ ‖soundRest‖+‖Z []‖ := by
      rw [show u = soundRest+Z [] t z.2 from read t z.2]
      exact (norm_add_le _ _).trans (add_le_add (le_refl ‖soundRest‖)
        (((Z [] t).norm_coe_le_norm z.2).trans ((Z []).norm_coe_le_norm t)))
    have hc := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
    have vv := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
    change ‖u.snd‖+|u.fst| ≤ _
    change |u.fst| ≤ ‖u‖ at hc
    linarith only [hc,vv,hn]

end ChaplyginBlowup.Seed
