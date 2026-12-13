import ChaplyginBlowup.AcousticDriveJacobiSourceTrace
import ChaplyginBlowup.AcousticJacobiBesselTraceBound
import ChaplyginBlowup.AcousticJacobiSameSourceTrace
import ChaplyginBlowup.AcousticJacobiValueSobolev
import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The coefficient of the regularized density gradient in G₁ is a
vector entry of the same acoustic feedback used for the pressure.
Its continuity therefore follows from the spatial Sobolev traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff Distributions ENNReal LineDeriv RealInnerProductSpace BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open Helmholtz Sobolev TimeSobolev HasContinuousBoundedSpatialDerivativesTo

local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem spatial_modulus_of_continuous_derivative
    {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {A : Icc (0:ℝ) T → Space → E} (hA : HasContinuousBoundedSpatialDerivativesTo n A)
    (l : List Space) (hl : l.length ≤ n) (s : Icc (0:ℝ) T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : Icc (0:ℝ) T, dist t s < δ →
      ∀ᵐ x ∂(volume : Measure Space), ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε := by
  obtain ⟨F,hF,hRep⟩ := hA l hl
  have hAt : ContinuousAt F s := hF.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt ε hε
  refine ⟨δ,hδ,fun t ht => Eventually.of_forall fun x => ?_⟩
  rw [← hRep t x,← hRep s x,← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := F t) (g := F s) x).trans (hNear ht).le

set_option maxHeartbeats 12500000 in
/-- Read the two Bessel inputs from the same acoustic trace, using the
physical sound speed as a continuous spatial multiplier. -/
theorem AcousticDriveSolution.exists_besselInputTraceJets_of_sobolevBackground
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (m : ℕ) (W : List Space → Trace T EnergySpace) (hW₀ : W [] = Y.energyTrace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) :
    ∃ U : Bool × Fin 3 → List Space → Trace T Sobolev.SpatialL2,
      (∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t)) ∧
      (∀ j, U j [] (leftEndpoint hT.le) = 0) ∧
      ∀ j (t : Icc (0:ℝ) T), ∀ᵐ x ∂(volume : Measure Space),
        U j [] t x = ((if j.1 then c (t,x)*Y.state.p (t,x) else Y.state.q (t,x) j.2):ℂ) := by
  let I := Icc (0:ℝ) T
  let A (j : Bool × Fin 3) (t : I) (x : Space) : ℂ →L[ℝ] ℂ :=
    if j.1 then c (t,x) • ContinuousLinearMap.id ℝ ℂ else ContinuousLinearMap.id ℝ ℂ
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  let g (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hcs (t : I) : ContDiff ℝ ∞ (fun x : Space => c (t,x)) := contDiffOn_univ.mp
    (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hcs t).sub contDiff_const).prodMk (hv t))
  have hC (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) (x : Space) => c (t,x)) := by
    have h := (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := n) le_rfl G g hg
      (hG (n+2)) hG₀).map (WithLp.fstL 2 ℝ ℝ Space) hg
    change HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) (x : Space) => c (t,x)-1) at h
    simpa only [sub_add_cancel] using h.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hcs t).sub contDiff_const) (fun _ => contDiff_const)
  have hA (j : Bool × Fin 3) (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (A j) := by
    rcases j with ⟨flag,i⟩
    cases flag
    · exact HasContinuousBoundedSpatialDerivativesTo.const (ContinuousLinearMap.id ℝ ℂ)
    · exact (hC n).map L hcs
  choose b hb _ using fun j => exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT.le (hA j)
  exact Y.exists_bessel_input_traceJets hc m W hW₀ hW b hb
    (fun j l hl => spatial_modulus_of_continuous_derivative (hA j m) l hl)

private theorem jacobiBesselValueCoefficient_of_pressureVector
    (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) (i j : Fin 3) (z : SpaceTime) :
    jacobiBesselValueCoefficient a R v i (true,j) z =
      -((weightedKineticPressureFeedback a R c v z (energyPairMap (0,axis j))).snd i) := by
  rw [weightedKineticPressureFeedback_snd]
  change _ = -((weightedPressureOperator a R c v z (0,axis j)) i)
  rw [weightedPressureOperator_apply]
  simp only [jacobiBesselValueCoefficient,conjugatingPressureSource,if_true,mul_zero,zero_smul,sub_zero,
    PiLp.add_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 11000000 in
/-- The decaying row of the G₁ multiplier is read from the pressure
feedback. The other row is a fixed derivative of the weight. -/
theorem exists_jacobiBesselValueMultiplier_spatialSup_from_pressureFeedback :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a : ℝ) {R : ℝ}, 0 < R → ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (t : ℝ),
    let Q (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    ContDiff ℝ ∞ Q → ∀ (i : Fin 3) (j : Bool × Fin 3) (n : ℕ) (l : List (Fin 3)), l.length ≤ n →
    let A (x : Space) := jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    let Afar (x : Space) := (if j.1 then 0 else conjugatingLogGradient a R x i) • ContinuousLinearMap.id ℝ ℂ
    let E := |a| * (max 1 R⁻¹)^(n+1)*(2:ℝ)^((n+1)^2)
    ∀ x,
      ‖orderedDerivative (l.map axis) A x‖ ≤ K*(‖orderedDerivative (l.map axis) Q x‖+E) ∧
      ‖orderedDerivative (l.map axis) Afar x‖ ≤ K*E := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  let F (i : Fin 3) := L.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let V (i : Fin 3) : AcousticFibre →L[ℝ] ℝ := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (WithLp.sndL 2 ℝ ℝ Space)
  let M (i j : Fin 3) := L.comp (-((V i).comp
    (ContinuousLinearMap.apply ℝ AcousticFibre (energyPairMap (0,axis j)))))
  let K := 1+(∑ i : Fin 3, ‖F i‖)+∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖
  have hF₀ : 0 ≤ ∑ i : Fin 3, ‖F i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (F i)
  have hM₀ : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (M i j)
  have hK : 0 < K := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos hF₀) hM₀
  have hF (i : Fin 3) : ‖F i‖ ≤ K := by
    have h : ‖F i‖ ≤ ∑ j : Fin 3, ‖F j‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (F k)) (Finset.mem_univ i)
    exact h.trans (by dsimp only [K]; linarith only [hM₀])
  have hM (i j : Fin 3) : ‖M i j‖ ≤ K := by
    have h : ‖M i j‖ ≤ ∑ k : Fin 3, ‖M i k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (M i k)) (Finset.mem_univ j)
    have h' : (∑ k : Fin 3, ‖M i k‖) ≤ ∑ k : Fin 3, ∑ d : Fin 3, ‖M k d‖ :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun d _ => norm_nonneg (M k d)) (Finset.mem_univ i)
    exact h.trans (h'.trans (by dsimp only [K]; linarith only [hF₀]))
  refine ⟨K,hK,?_⟩
  intro a R hR c v t Q hQ i j n l hl A Afar E x
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let g := conjugatingLogGradient a R
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hG : ‖orderedDerivative (l.map axis) g x‖ ≤ E :=
    norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR l hl x
  rcases j with ⟨flag,j⟩
  cases flag
  · have hEq : A = (F i) ∘ g := rfl
    have hSame : Afar = A := rfl
    rw [hSame,hEq,orderedDerivative_map isOpen_univ _ (F i) hg.contDiffOn (mem_univ x)]
    have hLocal := ((F i).le_of_opNorm_le (hF i) _).trans (mul_le_mul_of_nonneg_left hG hK.le)
    exact ⟨hLocal.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hK.le),hLocal⟩
  · have hEq : A = M i j ∘ Q := by
      funext y
      change L (jacobiBesselValueCoefficient a R v i (true,j) (t,y)) =
        L (-((weightedKineticPressureFeedback a R c v (t,y) (energyPairMap (0,axis j))).snd i))
      rw [jacobiBesselValueCoefficient_of_pressureVector]
    have hZero : Afar = (fun _ : Space => (0 : ℂ →L[ℝ] ℂ)) := by
      funext y
      change (0:ℝ) • ContinuousLinearMap.id ℝ ℂ = 0
      exact zero_smul ℝ (ContinuousLinearMap.id ℝ ℂ)
    rw [hEq,orderedDerivative_map isOpen_univ _ (M i j) hQ.contDiffOn (mem_univ x),hZero,orderedDerivative_zero]
    refine ⟨((M i j).le_of_opNorm_le (hM i j) _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hK.le),?_⟩
    simpa only [Pi.zero_apply,norm_zero] using mul_nonneg hK.le hE

set_option maxHeartbeats 14000000 in
theorem exists_jacobiBesselValue_continuousTraceJets_of_pressureFeedback
    {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (i : Fin 3) (m : ℕ)
    (U : Bool × Fin 3 → List Space → Trace T Sobolev.SpatialL2)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t))
    (hU₀ : ∀ j, U j [] (leftEndpoint hT) = 0) :
    let I := Icc (0:ℝ) T
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ t, ContDiff ℝ ∞ (Q t)) → (∀ n, HasContinuousBoundedSpatialDerivativesTo n Q) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t)) ∧
      G [] (leftEndpoint hT) = 0 ∧
      ∀ t : I, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re := by
  intro I Q hQ hQJ
  let E := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  let L : AcousticFibre →L[ℝ] ℝ := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (WithLp.sndL 2 ℝ ℝ Space)
  let A (j : Bool × Fin 3) (t : I) (x : Space) :=
    jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
  let g := conjugatingLogGradient a R
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hG (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo (T := T) n (fun _ => g) :=
    of_timeIndependent g hg (fun l _ => ⟨B l,hB l⟩)
  have hCoeff (j : Bool × Fin 3) :
      (∀ t, ContDiff ℝ ∞ (A j t)) ∧ ∀ n, HasContinuousBoundedSpatialDerivativesTo n (A j) := by
    rcases j with ⟨bit,j⟩
    cases bit with
    | false =>
      let M := E.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
      have hEq : A (false,j) = fun _ x => M (g x) := by
        funext t x
        rfl
      rw [hEq]
      exact ⟨fun _ => M.contDiff.comp hg,fun n => (hG n).map M (fun _ => hg)⟩
    | true =>
      let F := ContinuousLinearMap.apply ℝ AcousticFibre (energyPairMap (0,axis j))
      let M := E.comp (-(L.comp F))
      have hEq : A (true,j) = fun t x => M (Q t x) := by
        funext t x
        change E (jacobiBesselValueCoefficient a R v i (true,j) (t,x)) =
          E (-((weightedKineticPressureFeedback a R c v (t,x) (energyPairMap (0,axis j))).snd i))
        rw [jacobiBesselValueCoefficient_of_pressureVector a R c v i j]
      rw [hEq]
      exact ⟨fun t => M.contDiff.comp (hQ t),fun n => (hQJ n).map M hQ⟩
  choose b hb _ using fun j => exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT
    (hCoeff j).2
  let t₀ := leftEndpoint hT
  choose V hV hV₀ _ _ using fun j : Bool × Fin 3 =>
    exists_besselGradientTrace_wordMaximum hT m j.2 (U j) (hU j) (hU₀ j)
  obtain ⟨G,hG,hRep⟩ := exists_jacobiBesselValue_continuousTraceJets i (m+1)
    (fun j => U j []) V hV hV₀ (fun j => (hCoeff j).1) b hb
    (fun j l hl => spatial_modulus_of_continuous_derivative ((hCoeff j).2 (m+1)) l hl)
  refine ⟨G,hG,?_,hRep⟩
  apply Lp.ext
  have hZero (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      (besselGradientL2 j.2 (U j [] t₀)) x = 0 := by
    rw [show U j [] t₀ = 0 from hU₀ j,map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure Space)
  filter_upwards [hRep t₀,ae_all_iff.mpr hZero,Lp.coeFn_zero ℝ 2 (volume : Measure Space)] with x hx hz h₀
  rw [hx,show (0 : ScalarL2) x = 0 from h₀]
  simp only [hz,Complex.zero_re,mul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 18000000 in
/-- Recover the time-continuous real vector G₁ from the pressure
feedback and the same weak Jacobi source, one order above the acoustic
trace. The two acoustic inputs and the distributional readout use the
same sound and potential velocity fields. -/
theorem AcousticDriveSolution.exists_actualJacobiValue_vectorTrace
    {T a R : ℝ} {hT : 0 < T} (hR : 0 < R) {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (m : ℕ) (W : List Space → Trace T EnergySpace) (hW₀ : W [] = Y.energyTrace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (B : MassSlabL2 T ρ) (S : Fin 3 → TimeL2 T Sobolev.SpatialL2)
    (Z : TimeL2 T ScalarL2) (Q : Fin 3 → TimeL2 T ScalarL2) :
    let τ := timeMeasure T
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let L := complexifySpatialL2.compLpL 2 τ
    let A (t : Icc (0:ℝ) T) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ t, ContDiff ℝ ∞ (A t)) → (∀ n, HasContinuousBoundedSpatialDerivativesTo n A) →
    (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) →
    (∀ j, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) j) =ᵐ[volume] Q j t) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (S i t x).re = B (t,x) i) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ i, boundedSobolevCoefficient 0 (g t i)) →
    (∀ i, ∀ᵐ t ∂τ, D (S i t) =
      (∑ j, smulLeftCLM ℂ (C t i j) (∂_{axis j} (physicalBesselDist (D (L Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (L (Q j) t))))) →
    ∃ (U : Bool × Fin 3 → List Space → Trace T Sobolev.SpatialL2)
      (V : Fin 3 → List Space → Trace T ScalarL2) (F : List Space → Trace T TimeSobolev.SpatialL2),
      (∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t)) ∧
      (∀ j, U j [] (leftEndpoint hT.le) = 0) ∧
      (∀ j (t : Icc (0:ℝ) T), ∀ᵐ x ∂(volume : Measure Space), U j [] t x =
        ((if j.1 then c (t,x)*Y.state.p (t,x) else Y.state.q (t,x) j.2):ℂ)) ∧
      (∀ i t, HasSpatialWeakDerivativesTo (m+1) (fun l => V i l t)) ∧
      (∀ i (t : Icc (0:ℝ) T), ∀ᵐ x ∂(volume : Measure Space), V i [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      (∀ i, V i [] (leftEndpoint hT.le) = 0) ∧
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (V i []) t x = B (t,x) i) ∧
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => F l t)) ∧
      F [] (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (F []) t x = B (t,x) := by
  intro τ C g L A hA hAJ hZ hQ hS hC hg hD
  obtain ⟨U,hU,hU₀,hURep⟩ := Y.exists_besselInputTraceJets_of_sobolevBackground hc hv G hG hG₀ m W hW₀ hW
  have hz (j : Fin 3) : ∀ᵐ t ∂τ, traceExtension hT.le (U (true,j) []) t = L Z t :=
    traceExtension_eq_complexify_timeL2_of_rep hT (U (true,j) []) Z (fun z => c z*Y.state.p z)
      (fun t => by simpa using hURep (true,j) t) hZ
  have hq (j : Fin 3) : ∀ᵐ t ∂τ, traceExtension hT.le (U (false,j) []) t = L (Q j) t :=
    traceExtension_eq_complexify_timeL2_of_rep hT (U (false,j) []) (Q j) (fun z => Y.state.q z j)
      (fun t => by simpa using hURep (false,j) t) (hQ j)
  choose V hV hV₀ hValue using fun i : Fin 3 =>
    exists_jacobiBesselValue_continuousTraceJets_of_pressureFeedback (c := c) (a := a) (v := v)
      hT.le hR i m U hU hU₀ hA hAJ
  have hVRep (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (V i []) t x = B (t,x) i :=
    jacobiValueTrace_rep_of_distribution hT i (fun j => U j []) (V i []) (S i) (L Z)
      (fun j => L (Q j)) B (hS i) hz hq (hValue i) (fun t ht => hC t ht i) (fun t ht => hg t ht i) (hD i)
  obtain ⟨F,hF,hF₀,hFRep⟩ := exists_jacobiPhysicalValue_traceJets hT (m+1) B V hV hV₀ hVRep
  exact ⟨U,V,F,hU,hU₀,hURep,hV,hValue,hV₀,hVRep,hF,hF₀,hFRep⟩

end ChaplyginBlowup.Acoustic
