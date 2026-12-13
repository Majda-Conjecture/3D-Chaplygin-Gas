import ChaplyginBlowup.SeedPreparedProfilesPhysicalReflection
import ChaplyginBlowup.SoundSlabCorrectionReflection

/-! The physical reflection conclusion for all terms, the finite oscillatory
sum and its unmodified acoustic residual, on both time faces of the slow slab. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Angle

theorem PreparedFiniteSeedHistory.residual_reflect_of_graph
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) (freq : ℝ) :
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let F (z : SpaceTime) := soundJetResidual (U z) (fderivWithin ℝ U S z)
    (∀ z ∈ S, U (soundSpaceReflect z) = soundStateReflect (U z)) →
    ∀ z ∈ S, F (soundSpaceReflect z) = soundStateReflect (F z) := by
  intro S W U F graph
  obtain ⟨_,_,_,_,_,_,sw,sφ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := data
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (div_pos hτ hμ)).prod uniqueDiffOn_univ
  have maps : MapsTo soundSpaceReflect S S := fun _ h => ⟨h.1,mem_univ _⟩
  have sg : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (sφ.const_smul freq)
  have su : ContDiffOn ℝ ∞ U S := sw.add (ContDiffOn.sum (fun j hj =>
    (((regular j hj).1.comp sg (fun _ hz => ⟨hz,mem_univ _⟩)).const_smul ((freq⁻¹)^j))))
  have twice (u : SoundState) : soundStateReflect (soundStateReflect u) = u := by
    simp only [soundStateReflect_apply,neg_neg,Prod.mk.eta]
  have fixed : EqOn (reflectSoundCorrection U) U S := fun z hz => by
    change soundStateReflect (U (soundSpaceReflect z)) = U z
    rw [graph z hz,twice]
  have same := soundJetResidualWithin_indicator_reflect unique maps (su.differentiableOn (by simp)) fixed
  intro z hz
  have h := same hz
  change soundStateReflect (S.indicator F (soundSpaceReflect z)) = S.indicator F z at h
  rw [Set.indicator_of_mem (maps hz),Set.indicator_of_mem hz] at h
  exact (twice _).symm.trans (congrArg soundStateReflect h)

theorem exists_actualSeed_reflected_finite_family :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r H Ht : ℝ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < H ∧ 0 < Ht ∧
    ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 ≤ N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K ∧
      let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      (∀ j ∈ Finset.Icc 1 N, ∀ e ∈ S ×ˢ (univ : Set ℝ), V j (soundProfileInputReflect e) = soundStateReflect (V j e)) ∧
      ∀ freq : ℝ, let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
        let F (z : SpaceTime) := soundJetResidual (U z) (fderivWithin ℝ U S z)
        ∀ z ∈ S, U (soundSpaceReflect z) = soundStateReflect (U z) ∧ F (soundSpaceReflect z) = soundStateReflect (F z) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,H,Ht,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hH,hHt,choose⟩ :=
    exists_preparedFiniteSeedHistory_with_ray
  refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,H,Ht,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hH,hHt,?_⟩
  intro X₀ hX₀ τ μ hτ ltτ hμ ltμ N hN
  obtain ⟨w,φ,m,a,P₂,V,K,data,X,Y,sX,_,inv,init,_,ode,phase,_,ray,_,cutoff,sym⟩ :=
    choose X₀ hX₀ hτ ltτ hμ ltμ N hN
  have even : Function.Even (fun x => a (0,x)) := by
    intro x
    change a (0,-x) = a (0,x)
    rw [cutoff,cutoff,smul_neg,SpatialCutoff.cutoff_even]
  obtain ⟨profiles,graph⟩ := data.profiles_reflect_on_selected_flow hX₀ hτ hμ hN (sX.of_le (by simp))
    inv init ode phase (fun z hz => (ray z hz).2) even sym
  refine ⟨w,φ,m,a,P₂,V,K,data,profiles,?_⟩
  intro freq U F z hz
  exact ⟨graph freq z hz,data.residual_reflect_of_graph hτ hμ freq (graph freq) z hz⟩

end ChaplyginBlowup.Seed
