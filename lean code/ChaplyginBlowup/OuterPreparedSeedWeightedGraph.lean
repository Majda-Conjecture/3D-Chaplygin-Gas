import ChaplyginBlowup.FlowReflection
import ChaplyginBlowup.SeedRayGeometryReflection
import ChaplyginBlowup.RayMaterialUniqueness
import ChaplyginBlowup.SoundEnergyReflection
import ChaplyginBlowup.SoundProfileReflection
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.CompactSlabPhysicalL2Jets
import ChaplyginBlowup.ScaledSlabSobolevFromPhysicalTraces
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace
import ChaplyginBlowup.ConjugatingWeight

/-! Construct the initial weighted Newton graph from the selected finite
seed itself. Its physical trace determines each lift uniquely. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 20000000 in
theorem PreparedFiniteSeedHistory.existsUnique_weighted_base_graph
    {X τ μ speed A Q At Qt B Rn P r M Mt freq : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) (hf : 0 < freq) (aw R : ℝ) (b : ℕ) :
    let T := τ/μ
    let hT := div_pos hτ hμ
    let W (y : SpaceTime) : SoundState := (w.v y.1 y.2,(w.ρ y.1 y.2)⁻¹)
    let U (y : SpaceTime) := W y+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ y)
    ∃! base : ScaledSoundCorrectionSpace hT.le hf b,
      (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
      ∀ n : ℕ, ∃ upper : ScaledSoundCorrectionSpace hT.le hf (b+n),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n) upper = base := by
  intro T hT W U
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let F (y : SpaceTime) := conjugatingWeight aw R y.2 • (soundFibreEquiv (U y)-soundRest)
  obtain ⟨_,_,_,_,_,_,smW,smφ,_,_,_,outside,_,_,_,_,_,_,_,_,_,_,_,_,_,compact,profiles,_⟩ := data
  have graph : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (smφ.const_smul freq)
  have smU : ContDiffOn ℝ ∞ U S := smW.add (ContDiffOn.sum fun j hj =>
    ((profiles j hj).1.comp graph (fun y hy => ⟨hy,mem_univ _⟩)).const_smul ((freq⁻¹)^j))
  have smF : ContDiffOn ℝ ∞ F S := ((conjugatingWeight_contDiff aw R).comp contDiff_snd).contDiffOn.smul
    ((soundFibreEquiv.contDiff.comp_contDiffOn smU).sub contDiffOn_const)
  let support := K ∪ Metric.closedBall (0:Space) (2+T)
  have hK : IsCompact support := compact.union (isCompact_closedBall _ _)
  have off (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ support) : F (t,x) = 0 := by
    have hk : x ∉ K := fun h => hx (Or.inl h)
    have hb : x ∉ Metric.closedBall (0:Space) (2+T) := fun h => hx (Or.inr h)
    have hn : 2+T < ‖x‖ := lt_of_not_ge (fun h => hb (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
    have hU : U (t,x) = (0,1) := by
      change W (t,x)+(∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,x))) = _
      rw [Finset.sum_eq_zero (fun j hj => by
        rw [show V j (phaseGraph freq φ (t,x)) = 0 from (profiles j hj).2.2 t ht x hk _,smul_zero]),add_zero]
      exact outside t ht x hn
    change conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest) = 0
    rw [hU,show soundFibreEquiv ((0,1):SoundState)=soundRest from rfl,sub_self,smul_zero]
  obtain ⟨D,rep,weak,rate⟩ := exists_compactSlab_physicalL2Jets hT hK smF off
  let Z (i : Fin 3) := D i.val
  let graphOf (k : ℕ) : ScaledSoundCorrectionSpace hT.le hf k :=
    scaledSlabSobolevOfPhysicalTraces hT.le hf 2 k Z (fun i => weak i.val)
      (fun i l t _ => rate i.val l t)
  have read (k : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 k (graphOf k) = D 0 [] := by
    apply ContinuousMap.ext
    intro t
    exact scaledSlabSobolevValue_ofPhysicalTraces hT.le hf 2 k Z (fun i => weak i.val)
      (fun i l t _ => rate i.val l t) t
  have physical (t : I) : (D 0 [] t : Space → AcousticFibre) =ᵐ[volume] fun x => F (t,x) := rep 0 [] t
  refine ⟨graphOf b,⟨?_,?_⟩,?_⟩
  · intro t
    rw [read]
    exact physical t
  · intro n
    refine ⟨graphOf (b+n),scaledSlabSobolevBaseTrace_injective hT hf 2 b ?_⟩
    rw [scaledSlabSobolevBaseTrace_lower,read,read]
  · intro z h
    apply scaledSlabSobolevBaseTrace_injective hT hf 2 b
    rw [read]
    exact ContinuousMap.ext fun t => Lp.ext ((h.1 t).trans (physical t).symm)

end ChaplyginBlowup.Seed

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem closed_weighted_trace_reflection_of_physical_parity {T : ℝ} (hT : 0 < T)
    (a R : ℝ) (U : SpaceTime → SoundState) (W : Trace T EnergySpace)
    (hc : ContinuousOn U (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hr : ∀ t : Icc (0:ℝ) T, (W t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest))
    (hs : ∀ z ∈ Ico (0:ℝ) T ×ˢ (univ : Set Space), U (soundSpaceReflect z) = soundStateReflect (U z)) :
    W = soundTraceReflection T W := by
  let I := Icc (0:ℝ) T
  have slice (x : Space) : ContinuousOn (fun t => U (t,x)) I :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun s h => ⟨h,mem_univ _⟩)
  have parity (x : Space) (t : I) : U (t,-x) = soundStateReflect (U (t,x)) :=
    EqOn.of_subset_closure (s := Ico 0 T) (t := I)
      (fun s h => hs (s,x) ⟨h,mem_univ _⟩) (slice (-x))
      (soundStateReflect.continuous.comp_continuousOn (slice x))
      Ico_subset_Icc_self (by change Icc (0:ℝ) T ⊆ closure (Ico 0 T); rw [closure_Ico hT.ne]) t.property
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  have hn := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae (hr t)
  filter_upwards [hr t,hn,soundTraceReflection_ae W t] with x hx hn hrefl
  change (W t : Space → AcousticFibre) (-x) =
    conjugatingWeight a R (-x) • (soundFibreEquiv (U (t,-x))-soundRest) at hn
  rw [hx,hrefl,hn,map_smul,show conjugatingWeight a R (-x) = conjugatingWeight a R x by
    simp only [conjugatingWeight,norm_neg],parity]
  congr 1
  apply (WithLp.equiv 2 (ℝ × Space)).injective
  change ((U (t,x)).snd-1,(U (t,x)).fst-0) =
    ((U (t,x)).snd-1,-(-(U (t,x)).fst-0))
  simp only [sub_zero,neg_neg]

theorem finite_seed_weighted_trace_reflection {T : ℝ} (hT : 0 < T) (freq a R : ℝ) (N : ℕ)
    (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) (W : Trace T EnergySpace) :
    let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
    let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ContinuousOn U (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    (∀ t : Icc (0:ℝ) T, (W t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) →
    (∀ z ∈ S, φ (soundSpaceReflect z) = -φ z) →
    (∀ j ∈ Finset.Icc 1 N, ∀ w ∈ S ×ˢ (univ : Set ℝ), V j (soundProfileInputReflect w) = soundStateReflect (V j w)) →
    W = soundTraceReflection T W := by
  intro S U hc hr hZ hφ hV
  exact closed_weighted_trace_reflection_of_physical_parity hT a R U W hc hr
    (finiteSoundPhaseGraph_reflect N freq hZ hφ hV)

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
open scoped RealInnerProductSpace BoundedContinuousFunction

set_option maxHeartbeats 18000000 in
/-- Uniqueness of the physical propagation fixes the parity of the selected
base and its selected phase, including the terminal slice. -/
theorem PreparedFiniteSeedHistory.closed_parent_phase_reflection
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) :
    let T := τ/μ
    ∀ t ∈ Icc (0:ℝ) T, ∀ x : Space,
      (w.v t (-x),(w.ρ t (-x))⁻¹) = soundStateReflect (w.v t x,(w.ρ t x)⁻¹) ∧
      φ (t,-x) = -φ (t,x) ∧ m (t,-x) = m (t,x) := by
  intro T
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨_,_,⟨Z,_,_,read,space,_⟩,sol,initV,initρ,sw,sφ,_,_,_,_,phase,initial,_⟩ := data
  have speedCap (t : I) (x : Space) : ‖w.v t x‖+(w.ρ t x)⁻¹ ≤ 2*(‖soundRest‖+‖Z []‖) := by
    let v := soundFibreEquiv (W (t,x))
    have hn : ‖v‖ ≤ ‖soundRest‖+‖Z []‖ := by
      rw [show v = soundRest+Z [] t x from read t x]
      exact (norm_add_le _ _).trans (add_le_add (le_refl _) (((Z [] t).norm_coe_le_norm x).trans
        ((Z []).norm_coe_le_norm t)))
    have hv := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) v
    have hc := (le_abs_self v.fst).trans (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) v)
    change ‖v.snd‖+v.fst ≤ _
    linarith only [hc,hv,hn]
  have odd : Function.Odd (w.v 0) := by
    rw [initV]
    intro x
    simp only [Pi.smul_apply,seedBaseField_odd X₀ x,smul_neg]
  have even : Function.Even (w.ρ 0) := by rw [initρ]; exact fun _ => rfl
  have sym := sol.odd_even_of_initial (by positivity : 0 ≤ 2*(‖soundRest‖+‖Z []‖))
    (fun t ht => speedCap ⟨t,Ico_subset_Icc_self ht⟩) odd even
  have hs (x : Space) : ContinuousOn (fun t => W (t,x)) I :=
    sw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  have base (t : ℝ) (ht : t ∈ I) (x : Space) : W (t,-x) = soundStateReflect (W (t,x)) := by
    apply EqOn.of_subset_closure (s := Ico 0 T) (t := I) _ (hs (-x))
      (soundStateReflect.continuous.comp_continuousOn (hs x)) Ico_subset_Icc_self
      (by change Icc (0:ℝ) T ⊆ closure (Ico 0 T); rw [closure_Ico hT.ne]) ht
    intro s h
    exact Prod.ext ((sym s h).1 x) (congrArg Inv.inv ((sym s h).2 x))
  let C := WithLp.sndL 2 ℝ ℝ Space
  obtain ⟨G,rep⟩ := exists_projected_smoothTimeField_of_acoustic_jets Z C space
  let vel (z : SpaceTime) := G.field (projIcc 0 T hT.le z.1) z.2
  have eqv (t : ℝ) (ht : t ∈ I) (x : Space) : vel (t,x) = w.v t x := by
    change G.field (projIcc 0 T hT.le t) x = _
    rw [projIcc_of_mem hT.le ht,rep]
    have e := congrArg (fun y : AcousticFibre => y.snd) (read ⟨t,ht⟩ x)
    change w.v t x = 0+(Z [] ⟨t,ht⟩ x).snd at e
    simpa only [C,WithLp.sndL_apply,zero_add] using e.symm
  have svel : ContDiffOn ℝ ∞ vel S := sw.fst.congr fun z hz => eqv z.1 hz.1 z.2
  have axisNe : axis (0:Fin 3) ≠ 0 := by
    intro hh
    have e := congrArg (fun y : Space => y 0) hh
    simp [axis] at e
  obtain ⟨X,Y,ψ,n,paths,M,normals,hX,_,sψ,_,_,_,_,invX,readψ,initX,eik,path⟩ :=
    exists_smooth_flowTransportedPhase hT G axisNe (0:Space) svel
  have hLip (t : ℝ) : LipschitzWith ‖G.derivative.field‖₊ (fun x => vel (t,x)) := by
    let u := projIcc 0 T hT.le t
    apply lipschitzWith_of_nnnorm_fderiv_le ((G.smooth u).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (G.field u : Space → Space) x‖ ≤ ‖G.derivative.field‖
    rw [← G.derivativeField_eq]
    exact ((G.derivative.field u).norm_coe_le_norm x).trans (G.derivative.field.norm_coe_le_norm u)
  have ode (t : ℝ) (ht : t ∈ I) (x : Space) := (path x ⟨t,ht⟩).2.2.2.1
  have ox := particleFlow_odd_of_odd (T := T) (v := vel) (X := X) (fun t _ => hLip t)
    hX.continuousOn (fun x => (initX x).1) ode (fun t ht x => by
      change vel (t,-x) = -vel (t,x)
      rw [eqv t ht,eqv t ht]
      exact congrArg Prod.fst (base t ht x))
  have same : EqOn φ ψ S := particleMaterial_eqOn_of_sameCauchyProblem hT
    (X := X) (v := vel) (B := fun _ => (0 : ℝ →L[ℝ] ℝ)) (F := fun _ => (0:ℝ))
    (hX.of_le (by simp)) (fun t _ x => ⟨Y (t,x),(invX t x).2⟩) ode continuousOn_const continuousOn_const
    (sφ.differentiableOn (by simp)) (sψ.differentiableOn (by simp))
    (fun z hz => by
      rw [show vel z = w.v z.1 z.2 from eqv z.1 hz.1 z.2]
      simpa only [ContinuousLinearMap.zero_apply,zero_add] using (phase z hz).2.2)
    (fun z hz => by simpa only [ContinuousLinearMap.zero_apply,zero_add] using (eik z hz).2.2)
    (fun x => by
      have e := readψ 0 x
      rw [(initX x).1,sub_zero,real_inner_comm,Newtonian.inner_axis] at e
      exact (initial x).trans e.symm)
  have along (t : ℝ) (ht : t ∈ I) (x : Space) : φ (t,X (t,x)) = ⟪axis 0,x⟫ :=
    (same (show (t,X (t,x)) ∈ S from ⟨ht,mem_univ _⟩)).trans (by simpa only [sub_zero] using readψ t x)
  have rflPhase := transportedPhase_reflection (axis 0) sφ ox invX along
  intro t ht x
  exact ⟨base t ht x,(rflPhase t ht x).2.1,
    (phase (t,-x) ⟨ht,mem_univ _⟩).1.trans ((rflPhase t ht x).2.2.trans (phase (t,x) ⟨ht,mem_univ _⟩).1.symm)⟩

end ChaplyginBlowup.Seed

namespace ChaplyginBlowup.Seed
open Acoustic

/-- The physical background and the phase parity follow from this same seed.
Only the individual finite profile symmetries remain as inputs. -/
theorem PreparedFiniteSeedHistory.finite_field_reflection
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) (freq : ℝ) :
    let S := Ico (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    (∀ j ∈ Finset.Icc 1 N, ∀ y ∈ S ×ˢ (univ : Set ℝ), V j (soundProfileInputReflect y) = soundStateReflect (V j y)) →
    ∀ z ∈ S, U (soundSpaceReflect z) = soundStateReflect (U z) := by
  intro S W U profiles
  have h := data.closed_parent_phase_reflection hτ hμ
  exact finiteSoundPhaseGraph_reflect (Z := W) (φ := φ) N freq
    (fun z hz => (h z.1 (Ico_subset_Icc_self hz.1) z.2).1)
    (fun z hz => (h z.1 (Ico_subset_Icc_self hz.1) z.2).2.1) profiles

end ChaplyginBlowup.Seed
