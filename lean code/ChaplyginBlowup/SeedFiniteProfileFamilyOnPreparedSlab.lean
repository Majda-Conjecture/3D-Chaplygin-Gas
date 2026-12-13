import ChaplyginBlowup.SeedPreparedSpatialConeCoefficient
import ChaplyginBlowup.SoundProfileClosedRecursionStep
import ChaplyginBlowup.SeedSoundMeanEquation

/-! Construct all finite profiles on a prepared seed slab. At each
order the actual zero-data mean supplies the source for the same
transverse solution and next longitudinal profile. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic Ray Angle TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

/-- The actual mean, transverse correction and longitudinal primitive that
produce a finite family from its first two profiles. The equation for each
mean and the source of that equation refer to its own preceding family. -/
inductive FiniteProfileConstruction (T p : ℝ) (Z : SpaceTime → SoundState)
    (m : SpaceTime → Space) (initial : ℕ → SoundProfile) : ℕ → (ℕ → SoundProfile) → Prop where
  | initialPair : FiniteProfileConstruction T p Z m initial 2 initial
  | next {n : ℕ} {V : ℕ → SoundProfile}
      (previous : FiniteProfileConstruction T p Z m initial n V)
      (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space) (P : SoundProfile)
      {K K' : Set Space} (hK : IsCompact K) (hK' : IsCompact K')
      (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ univ))
      (hL : ContDiffOn ℝ ∞ L (Icc 0 T ×ˢ univ))
      (hData : ∀ x, L (0,x) = 0)
      (hSource : EqOn F (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
        (⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0)))
        (Ioo 0 T ×ˢ univ))
      (hMean : EqOn (soundJetLinearizationWithin (Icc 0 T ×ˢ univ) Z L) F (Icc 0 T ×ˢ univ))
      (hMeanOff : ∀ t ∈ Icc 0 T, ∀ x ∉ K, L (t,x) = 0)
      (hκData : ∀ x θ, κ ((0,x),θ) = 0)
      (hEquations : ClosedProfileStepEquations T p n Z L m V κ P K K') :
      FiniteProfileConstruction T p Z m initial (n+1)
        (Function.update (Function.update V n (fun w => V n w+L w.1+(κ w,0))) (n+1) P)

set_option maxHeartbeats 27500000 in
theorem exists_seed_finiteProfileFamily_on_preparedSlab_with_equations (b : ℕ)
    {r M A : ℝ} (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    {T μ p : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {X Y m a : SpaceTime → Space} {f : ℝ → ℝ}
    (V₀ : ℕ → SoundProfile) (K₀ : Set Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let Prefix (n : ℕ) (V : ℕ → SoundProfile) (K : Set Space) :=
      IsCompact K ∧
      (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
      (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) ∧
      (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) ∧ V 1 = V₀ 1 ∧
      (∀ x θ, V 2 ((0,x),θ) = V₀ 2 ((0,x),θ)) ∧
      ∀ z θ, (V 2 (z,θ)).snd-(V₀ 2 (z,θ)).snd = (V 2 (z,0)).snd-(V₀ 2 (z,0)).snd
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ w ∈ Oθ, V₀ 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V₀ 1) w = (deriv f w.2 • a w.1,0)) →
    ∀ (W : Word → Trace T Cᵇ) (U D : Word → Trace T H),
      (∀ (t : I) x, soundFibreEquiv (Z (t,x)) = soundRest+W [] t x) →
      (∀ l t x, HasFDerivAt (W l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => W (i::l) t x)) x) →
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[volume] W l t) →
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalRHS l (fun j => W j t x)) →
      (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => W j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W l)) (F t) I t) →
      (∀ (t : I) k, gevreyPartialNorm b k r (fun l => U l t) ≤ M*μ ∧
        gevreyPartialNorm b k r (fun l => D l t) ≤ A*μ^2) →
      Prefix 2 V₀ K₀ → ∃ (V : ℕ → SoundProfile) (K : Set Space), Prefix N V K ∧ FiniteProfileConstruction T p Z m V₀ N V ∧
        ∀ L c : ℝ, 0 ≤ c →
        (∀ z ∈ S, ‖(Z z).fst‖+|(Z z).snd| ≤ c) →
        (∀ j ∈ Finset.Icc 1 2, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V₀ j ((t,x),θ) = 0) →
        ∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0 := by
  intro I S O Ω Oθ v Prefix hZ hφ hm hGeo hφm hX hY hXY hXdot hLead W U D hW hSpace hU hD hTime hBase hStart
  have hSolve (K : Set Space) (hK : IsCompact K) :=
    exists_seedSoundMean_of_smoothSource b hr hM hA hT hμ
      Z hZ W U D hW hSpace hU hD hTime hBase (K := K) hK
  let Cone (n : ℕ) (V : ℕ → SoundProfile) := ∀ L c : ℝ, 0 ≤ c →
    (∀ z ∈ S, ‖(Z z).fst‖+|(Z z).snd| ≤ c) →
    (∀ j ∈ Finset.Icc 1 2, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V₀ j ((t,x),θ) = 0) →
    ∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0
  let C₁ := ∑ j : Fin 3, ‖W [j]‖
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => norm_nonneg (W [j])
  have hGrad := preparedTrace_spatialConeCoefficient W hZ hW hSpace
  suffices h : ∀ n, 2 ≤ n → n ≤ N → ∃ V K, Prefix n V K ∧ FiniteProfileConstruction T p Z m V₀ n V ∧ Cone n V by exact h N hN le_rfl
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact fun _ => ⟨V₀,K₀,hStart,.initialPair,fun _ _ _ _ h => h⟩
  | succ n hn ihn =>
    intro hnN
    have hn' : n < N := by omega
    obtain ⟨V,K,⟨hK,hP,hCancel,hMeanZero,hVone,hVtwo,hScalar⟩,hChain,hOldCone⟩ := ihn hn'.le
    obtain ⟨F,hF,hFE,hFS⟩ := exists_closedProfileMeanSource_with_commonSupport
      (n := n) hT hp.le (show 1 ≤ n by omega) hK.isClosed hm
      (fun j hj => (hP j hj).1) (fun j hj => (hP j hj).2.2)
    obtain ⟨L,hL,hL₀,hLE,B,_,hLS⟩ := hSolve K hK F hF hFS
    let C := K ∪ Metric.closedBall (0:Space) B
    have hC : IsCompact C := hK.union (isCompact_closedBall _ _)
    have hVSC (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (t : ℝ) (ht : t ∈ I)
        (x : Space) (hx : x ∉ C) (θ : ℝ) : V j ((t,x),θ) = 0 :=
      (hP j hj).2.2 t ht x (fun h => hx (Or.inl h)) θ
    have hLC (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ C) : L (t,x) = 0 := by
      by_contra h
      exact hx (Or.inr (hLS t ht (subset_tsupport (fun x => L (t,x)) h)))
    have hVLead (w : SpaceTime × ℝ) (hw : w ∈ Oθ) :
        V 1 w = (f w.2 • a w.1,0) ∧ profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0) := by
      rw [hVone]
      exact hLead w hw
    have hLO : EqOn (soundJetLinearizationWithin S Z L)
        (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
          (⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O :=
      (hLE.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).trans hFE
    obtain ⟨κ,P,C',hC',hEquations,hκ₀,_,hP₀,hNew,hStepCone,hCancel'⟩ := exists_soundProfile_closedRecursionStep_with_equations
      hT hp hn hn' hC hZ hφ hL hm hGeo hφm hX hY hXY hXdot hCancel
      (fun j hj => ⟨(hP j hj).1,(hP j hj).2.1⟩) hMeanZero hVLead hVSC hLC hLO
    let V' := Function.update (Function.update V n (fun w => V n w+L w.1+(κ w,0))) (n+1) P
    have hNextCone : Cone (n+1) V' := by
      intro R speed hSpeed₀ hSpeed hInitCone
      have hVcone := hOldCone R speed hSpeed₀ hSpeed hInitCone
      have hFCone := closedProfileMeanSource_zero_outside_cone (V := V) hT
        (show 1 ≤ n by omega) hF.continuousOn hFE hVcone
      have hLCone := seedMean_tsupport_in_moving_sourceCone hT hSpeed₀ hC₁
        hZ hL hLE hL₀ (fun z hz => hSpeed z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩) hGrad hFCone
      have hvBound (t : ℝ) (ht : t ∈ I) (x : Space) : ‖v (t,x)‖ ≤ speed :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hSpeed (t,x) ⟨ht,mem_univ x⟩)
      apply hStepCone R speed hvBound hVcone
      intro t ht x hx
      by_contra h
      have hBall := hLCone t ht (subset_tsupport (fun y => L (t,y)) h)
      exact hx.not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hBall)
    refine ⟨V',C',?_,.next hChain F L κ P hC hC' hF hL hL₀ hFE hLE hLC hκ₀ hEquations,hNextCone⟩
    refine ⟨hC',hNew,(fun j hj => hCancel' j (by omega)),?_,?_,?_,?_⟩
    · change ∀ z ∈ S, averageOf p (fun θ => V' (n+1) (z,θ)) = 0
      rw [show V' (n+1) = P from Function.update_self _ _ _]
      exact hP₀
    · change V' 1 = V₀ 1
      dsimp only [V']
      rw [Function.update_of_ne (by omega : 1 ≠ n+1),Function.update_of_ne (by omega : 1 ≠ n)]
      exact hVone
    · intro x θ
      change V' 2 ((0,x),θ) = V₀ 2 ((0,x),θ)
      dsimp only [V']
      rw [Function.update_of_ne (by omega : 2 ≠ n+1)]
      by_cases hn2 : 2 = n
      · subst n
        rw [Function.update_self]
        change V 2 ((0,x),θ)+L (0,x)+(κ ((0,x),θ),(0:ℝ)) = _
        rw [hL₀ x,hκ₀ x θ, add_zero,show ((0:Space),(0:ℝ)) = (0:SoundState) from rfl,add_zero]
        exact hVtwo x θ
      · rw [Function.update_of_ne hn2]
        exact hVtwo x θ
    · intro z θ
      change (V' 2 (z,θ)).snd-(V₀ 2 (z,θ)).snd = (V' 2 (z,0)).snd-(V₀ 2 (z,0)).snd
      dsimp only [V']
      rw [Function.update_of_ne (by omega : 2 ≠ n+1)]
      by_cases hn2 : 2 = n
      · subst n
        rw [Function.update_self]
        simp only [Prod.snd_add,add_zero,add_sub_right_comm,hScalar z θ]
      · rw [Function.update_of_ne hn2]
        exact hScalar z θ

set_option maxHeartbeats 27500000 in
theorem exists_seed_finiteProfileFamily_on_preparedSlab_with_cone (b : ℕ)
    {r M A : ℝ} (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    {T μ p : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {X Y m a : SpaceTime → Space} {f : ℝ → ℝ}
    (V₀ : ℕ → SoundProfile) (K₀ : Set Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let Prefix (n : ℕ) (V : ℕ → SoundProfile) (K : Set Space) :=
      IsCompact K ∧
      (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
      (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) ∧
      (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) ∧ V 1 = V₀ 1 ∧
      (∀ x θ, V 2 ((0,x),θ) = V₀ 2 ((0,x),θ)) ∧
      ∀ z θ, (V 2 (z,θ)).snd-(V₀ 2 (z,θ)).snd = (V 2 (z,0)).snd-(V₀ 2 (z,0)).snd
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ w ∈ Oθ, V₀ 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V₀ 1) w = (deriv f w.2 • a w.1,0)) →
    ∀ (W : Word → Trace T Cᵇ) (U D : Word → Trace T H),
      (∀ (t : I) x, soundFibreEquiv (Z (t,x)) = soundRest+W [] t x) →
      (∀ l t x, HasFDerivAt (W l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => W (i::l) t x)) x) →
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[volume] W l t) →
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalRHS l (fun j => W j t x)) →
      (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => W j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W l)) (F t) I t) →
      (∀ (t : I) k, gevreyPartialNorm b k r (fun l => U l t) ≤ M*μ ∧
        gevreyPartialNorm b k r (fun l => D l t) ≤ A*μ^2) →
      Prefix 2 V₀ K₀ → ∃ (V : ℕ → SoundProfile) (K : Set Space), Prefix N V K ∧
        ∀ L c : ℝ, 0 ≤ c →
        (∀ z ∈ S, ‖(Z z).fst‖+|(Z z).snd| ≤ c) →
        (∀ j ∈ Finset.Icc 1 2, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V₀ j ((t,x),θ) = 0) →
        ∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0 := by
  intro I S O Ω Oθ v Prefix hZ hφ hm hGeo hφm hX hY hXY hXdot hLead W U D hW hSpace hU hD hTime hBase hStart
  obtain ⟨V,K,hP,_,hc⟩ := exists_seed_finiteProfileFamily_on_preparedSlab_with_equations
    b hr hM hA hT hμ hp hN V₀ K₀ hZ hφ hm hGeo hφm hX hY hXY hXdot hLead W U D hW hSpace hU hD hTime hBase hStart
  exact ⟨V,K,hP,hc⟩

set_option maxHeartbeats 27500000 in
theorem exists_seed_finiteProfileFamily_on_preparedSlab (b : ℕ)
    {r M A : ℝ} (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    {T μ p : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {X Y m a : SpaceTime → Space} {f : ℝ → ℝ}
    (V₀ : ℕ → SoundProfile) (K₀ : Set Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let Prefix (n : ℕ) (V : ℕ → SoundProfile) (K : Set Space) :=
      IsCompact K ∧
      (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
      (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) ∧
      (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) ∧ V 1 = V₀ 1 ∧
      (∀ x θ, V 2 ((0,x),θ) = V₀ 2 ((0,x),θ)) ∧
      ∀ z θ, (V 2 (z,θ)).snd-(V₀ 2 (z,θ)).snd = (V 2 (z,0)).snd-(V₀ 2 (z,0)).snd
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ w ∈ Oθ, V₀ 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V₀ 1) w = (deriv f w.2 • a w.1,0)) →
    ∀ (W : Word → Trace T Cᵇ) (U D : Word → Trace T H),
      (∀ (t : I) x, soundFibreEquiv (Z (t,x)) = soundRest+W [] t x) →
      (∀ l t x, HasFDerivAt (W l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => W (i::l) t x)) x) →
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[volume] W l t) →
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalRHS l (fun j => W j t x)) →
      (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => W j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W l)) (F t) I t) →
      (∀ (t : I) k, gevreyPartialNorm b k r (fun l => U l t) ≤ M*μ ∧
        gevreyPartialNorm b k r (fun l => D l t) ≤ A*μ^2) →
      Prefix 2 V₀ K₀ → ∃ (V : ℕ → SoundProfile) (K : Set Space), Prefix N V K := by
  intro I S O Ω Oθ v Prefix hZ hφ hm hGeo hφm hX hY hXY hXdot hLead W U D hW hSpace hU hD hTime hBase hStart
  obtain ⟨V,K,hP,_⟩ := exists_seed_finiteProfileFamily_on_preparedSlab_with_cone b hr hM hA hT hμ hp hN
    V₀ K₀ hZ hφ hm hGeo hφm hX hY hXY hXdot hLead W U D hW hSpace hU hD hTime hBase hStart
  exact ⟨V,K,hP⟩

end ChaplyginBlowup.Seed
