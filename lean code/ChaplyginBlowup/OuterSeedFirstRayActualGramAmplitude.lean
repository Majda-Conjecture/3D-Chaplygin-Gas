import ChaplyginBlowup.OuterSeedFirstRayGramSpatialBounds
import ChaplyginBlowup.OuterSeedFirstRayCarlemanNorm
import ChaplyginBlowup.OuterSeedActualFirstRaySpatialClass

/-! The spatial coefficient bounds now drive the actual homogeneous
amplitude of the first ray, with its original activation weight. -/

noncomputable section

open Set Filter EulerLinearDuhamel
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Variational DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

private theorem first_gram_normal_ne_zero : n₀ ≠ 0 := by
  rw [first_outer_phase_normal_eq_axis_two]
  exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single])

/-- The actual first amplitude, in the original frame and with the
activation weight determined by its closed ray geometry. -/
def FirstOuterRayGramAmplitudeJets
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 ≤ μ) (budget : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let L := Metric.closedBall (0:Space) ℓ
  let D := ray.data
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let E := fixedTransverseFrame n₀ first_gram_normal_ne_zero
  let Q (t : I) (y : Space) := (velocityJacobian X (t,y)).comp E.toContinuousLinearMap
  let s₀ := leftEndpoint ray.time_pos.le
  let J := (K^2*(560*D.Θ^10/D.ε))*(1+T)
  ∃ (F F₁ Z Z₁ : ℝ → ℝ)
    (geometry : EulerPacketMovingFrame.PhysicalGeometryConclusion D F F₁ Z Z₁)
    (hEnd : μ*T ≤ D.time D.H) (H B R A : ℝ),
    let g := geometryActivationWeight geometry hμ hEnd
    let r := 2*R*(1+J*B)
    1 ≤ H ∧ 1 ≤ B ∧ 1 ≤ R ∧ 0 ≤ A ∧ Real.log H+Real.log B+Real.log R+A ≤ budget ∧
    (∀ t, 0 < g t) ∧ g s₀ = 1 ∧
    ∃ W : Space → Trace T P₂, ContDiff ℝ ∞ W ∧
      (∀ (y : L) (t : I), Q t y (W y t) = D.w y (μ*t)) ∧
      ∀ (n : ℕ) (t : I) (y : L),
        ‖iteratedFDerivWithin ℝ n (fun x => W x t) L y‖ ≤ g t*(2*J*weight n A r) ∧
        ‖iteratedFDerivWithin ℝ n (fun x => Q t x (W x t)) L y‖ ≤
          g t*(6*H*J*weight n A (max R r))

theorem FirstOuterRayGramAmplitudeJets.mono_budget
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {b c : ℝ} (h : FirstOuterRayGramAmplitudeJets ray hμ b) (hbc : b ≤ c) :
    FirstOuterRayGramAmplitudeJets ray hμ c := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,H,B,R,A,hH,hB,hR,hA,hCost,hg,hg₀,W,hW,hLift,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,H,B,R,A,hH,hB,hR,hA,hCost.trans hbc,hg,hg₀,W,hW,hLift,hJets⟩

set_option synthInstance.maxHeartbeats 450000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 24000000 in
/-- With the spatial class of the actual first parent flow and its own
weighted state, the first amplitude has the all-order label estimate
on its original closed ball and with the original normalization. -/
theorem exists_first_ray_actual_gram_amplitude_jets :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K aw Rw budget Hx rx Ax : ℝ} {f : Flow},
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)) →
      (hμ : 0 < μ) → 0 < ℓ → 1 ≤ K → 0 ≤ aw → 1 ≤ Hx → 1 ≤ rx → 0 ≤ Ax →
      let T := S/μ
      let I := Icc (0:ℝ) T
      WeightedSeedStateClass f T aw Rw budget →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (I ×ˢ (univ : Set Space)) →
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ Hx*weight n Ax rx) →
      FirstOuterRayGramAmplitudeJets ray hμ.le
        (C*(1+Real.log K+(Real.log Hx+Real.log rx+Ax)+budget)) := by
  rcases exists_first_ray_gram_spatial_class_of_state with ⟨C,hC,read⟩
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K aw Rw budget Hx rx Ax f ray hμ hℓ hK haw hHx hrx hAx T I state smooth hMap
  let D := ray.data
  let E := fixedTransverseFrame n₀ first_gram_normal_ne_zero
  have hK₀ := zero_lt_one.trans_le hK
  have classData := read ray hℓ hK haw hHx hrx hAx state smooth hMap E
  rcases classData with ⟨H,B,R,A,hH,hB,hR,hA,hLog,hFrame,hGen⟩
  have evolution := ray.exists_gram_evolution_with_amplitude hμ hK₀
  rcases evolution with ⟨F,F₁,Z,Z₁,geometry,hEnd,b,U,z₀,hb,_,hz₀,hColumn,hg,hg₀,hProp,_⟩
  let g := geometryActivationWeight geometry hμ.le hEnd
  let Cprop := K^2*(560*D.Θ^10/D.ε)
  have hCprop : 0 ≤ Cprop := by
    have hΘ : 0 ≤ D.Θ := zero_le_one.trans D.Theta_lower
    have hε := D.epsilon_pos.le
    dsimp only [Cprop]
    positivity
  have label := ray.exists_gram_amplitude_label_bounds hμ hℓ hK₀ E z₀ b U hb hColumn
    g hg hg₀ Cprop hCprop hProp
  rcases label with ⟨W,hW,_,hPhysical,hLabel⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,H,B,R,A,hH,hB,hR,hA,hLog,hg,hg₀,W,hW,hPhysical,?_⟩
  intro n t y
  have h := hLabel hA (zero_lt_one.trans_le hR) (zero_le_one.trans hB)
    (zero_le_one.trans hR) (zero_le_one.trans hH) (fun j _ => hGen j) hFrame n t y
  simpa only [hz₀,mul_one] using h


set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 23000000 in
/-- The actual Mach selection supplies the first normalized amplitude
with the source's fixed frame and activation weight. The Gram coefficient
and frame costs are absorbed into the same Mach scale as the seed. -/
theorem exists_exact_seed_with_actual_first_gram_amplitude_jets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X₀ := μ^(-1/(Rm*L))
        let z := X₀^(1/4:ℝ)
        let Tseed := 6*X₀^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let T := S/μ
        let ℓ := Real.exp (-8*z)
        let Rw := μ⁻¹*X₀^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X₀^L)
        let K := Real.exp (Cflow*G)
        0 < μ ∧ 12000 ≤ X₀ ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound Tseed μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound Tseed μ X₀ Ch old.flow ∧
          SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) old.flow ∧
          T < Tseed ∧ 1 ≤ Rw ∧ 1 ≤ G ∧
          WeightedSeedStateClass old.flow T (5/4) Rw (Cweighted*G) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => old.flow.v z.1 z.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ∀ hμ : 0 ≤ μ, FirstOuterRayGramAmplitudeJets ray hμ (C*G) := by
  intro Rm
  have selected := exists_exact_seed_with_actual_first_ray_spatial_class
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases selected with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cspace,
    hL,hInit,hState,hCh,hFlow,hCweighted,hCspace,selection⟩
  rcases exists_first_ray_actual_gram_amplitude_jets with ⟨Cgram,hCgram,amplitude⟩
  let C := Cgram*(1+Cflow+Cspace+Cweighted)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hCweighted,
    by dsimp only [C]; positivity,selection.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,hSmooth,
    ray,hTarget,hChild,Hx,rx,Ax,hHx,hrx,hAx,hSpaceCost,_,hJets⟩
  let X₀ := μ^(-1/(Rm*L))
  let G := 1+(1+Rm)*Real.log (X₀^L)
  have hK : 1 ≤ Real.exp (Cflow*G) := Real.one_le_exp (mul_nonneg hFlow (zero_le_one.trans hG))
  have hAmp := amplitude ray hμ (Real.exp_pos _) hK (by norm_num) hHx hrx hAx hWeighted hSmooth
    (fun n hn t x => (hJets n hn t x).1)
  have hBudget : Cgram*(1+Real.log (Real.exp (Cflow*G))+(Real.log Hx+Real.log rx+Ax)+Cweighted*G) ≤ C*G := by
    dsimp only [C]
    rw [mul_assoc,Real.log_exp]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hG,hSpaceCost]) hCgram.le
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,fun _ => hAmp.mono_budget hBudget⟩

end ChaplyginBlowup.Seed
