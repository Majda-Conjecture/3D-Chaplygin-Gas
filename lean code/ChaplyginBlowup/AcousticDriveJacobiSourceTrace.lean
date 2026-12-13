import ChaplyginBlowup.JacobiBesselTraceIdentification
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! Apply the gained trace estimates to the actual acoustic solution
used by the coupled inverse. The spatial and time constructions give
one and the same regularized Jacobi source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2)

local notation "CSpatialL2" => Sobolev.SpatialL2

private def finiteMultiplierTrace {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (m : ℕ) (l : List Space)
    (hMod : l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0,
      ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
        ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε) :
    Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E) :=
  if hl : l.length ≤ m then
    ⟨_,continuous_spatialOrderedMultiplier_of_spatialModulus A hA b hb l (hMod hl)⟩
  else 0

private theorem finiteMultiplierTrace_apply {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (m : ℕ) (l : List Space)
    (hMod : l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0,
      ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
        ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε)
    (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
    finiteMultiplierTrace A hA b hb m l hMod t = spatialOrderedMultiplier (hA t) b (hb t) l := by
  simp only [finiteMultiplierTrace,dif_pos hl,ContinuousMap.coe_mk]

set_option maxHeartbeats 17000000 in
theorem AcousticDriveSolution.exists_kineticTraceJets_of_symmetric
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hPos : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (m : ℕ) (W : List Space → Trace T EnergySpace)
    (hW : ∀ t : Icc 0 T, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hRep : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd))
    (b : List Space → ℝ) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let Q : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inr ℝ ℝ Space)).comp (WithLp.sndL 2 ℝ ℝ Space)
    let A (t : Icc (0:ℝ) T) (x : Space) := ((c (t,x))^2)⁻¹ • P+Q
    (∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l) →
    (∀ l : List Space, l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0,
      ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
        ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε) →
    ∃ U : List Space → Trace T EnergySpace, U [] = Y.energyTrace ∧
      ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t) := by
  intro P Q A hB hL
  have hA (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A t) := by
    have hct : ContDiff ℝ ∞ (fun x : Space => c (t,x)) :=
      contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have hInv := (hct.pow 2).inv (fun x => pow_ne_zero 2 (hPos t t.property x))
    exact (hInv.smul (contDiff_const (c := P))).add (contDiff_const (c := Q))
  let M (l : List Space) := finiteMultiplierTrace A hA b hB m l (hL l)
  have hM (l : List Space) (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
      M l t = spatialOrderedMultiplier (hA t) b (hB t) l :=
    finiteMultiplierTrace_apply A hA b hB m l (hL l) hl t
  let U (l : List Space) : Trace T EnergySpace :=
    ⟨fun t => spatialWeakOrderedProduct (fun j => M j t) (fun j => W j t) l,
      continuous_spatialWeakOrderedProduct M W l⟩
  refine ⟨U,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    change spatialWeakOrderedProduct (fun j => M j t) (fun j => W j t) [] = _
    rw [spatialWeakOrderedProduct_nil,hM [] (Nat.zero_le _)]
    have hMem : MemLp (A t) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound (hA t).continuous.aestronglyMeasurable (b [])
        (Eventually.of_forall (hB t []))
    rw [spatialOrderedMultiplier_nil _ _ _ hMem]
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae hMem (W [] t),hRep t] with x h₁ h₂
    rw [h₁,h₂]
    simp only [A,P,Q,add_apply,comp_apply,smul_apply,← map_smul,← map_add]
    apply congrArg energyPairMap
    apply Prod.ext <;> simp [WithLp.fstL,WithLp.sndL,inl,inr,smul_eq_mul]
  · intro t l e hl
    change IsSpatialWeakDerivative e (orderedJetProduct (fun j => M j t) (fun j => W j t) l)
      (orderedJetProduct (fun j => M j t) (fun j => W j t) (e::l))
    apply orderedJetProduct_weakDerivative (fun j => M j t) (fun j => W j t) l e e
    intro p hp
    have hLen := derivativePartitions_length hp
    rw [hM p.1 (by omega),hM (e::p.1) (by simp only [List.length_cons]; omega),add_comm]
    exact (hW t p.2 e (by omega)).spatialOrderedMultiplier (hA t) b (hB t) p.1

set_option maxHeartbeats 21500000 in
theorem AcousticDriveSolution.exists_bessel_input_traceJets {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v K : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f K)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (m : ℕ) (E : List Space → Trace T EnergySpace) (hE : E [] = Y.energyTrace)
    (hJets : ∀ t : Icc 0 T, HasSpatialWeakDerivativesTo m (fun l => E l t))
    (b : Bool × Fin 3 → List Space → ℝ) :
    let A (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) : ℂ →L[ℝ] ℂ :=
      if j.1 then c (t,x) • ContinuousLinearMap.id ℝ ℂ else ContinuousLinearMap.id ℝ ℂ
    (∀ j t l x, ‖orderedDerivative l (A j t) x‖ ≤ b j l) →
    (∀ j (l : List Space), l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0,
      ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
        ‖orderedDerivative l (A j t) x-orderedDerivative l (A j s) x‖ ≤ ε) →
    ∃ U : Bool × Fin 3 → List Space → Trace T CSpatialL2,
      (∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t)) ∧
      (∀ j, U j [] (leftEndpoint hT.le) = 0) ∧
      ∀ j (t : Icc (0:ℝ) T), ∀ᵐ x ∂(volume : Measure Space),
        U j [] t x = ((if j.1 then c (t,x)*Y.state.p (t,x) else Y.state.q (t,x) j.2):ℂ) := by
  intro A hb hL
  let P (j : Bool × Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (if j.1 then WithLp.fstL 2 ℝ ℝ Space else
      (EuclideanSpace.proj j.2 : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  let V (j : Bool × Fin 3) (l : List Space) : Trace T CSpatialL2 :=
    ((P j).compLpL 2 (volume : Measure Space)).compLeftContinuous ℝ (Icc (0:ℝ) T) (E l)
  have hAs (j : Bool × Fin 3) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A j t) := by
    have hct : ContDiff ℝ ∞ (fun x : Space => c (t,x)) :=
      contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    rcases j with ⟨s,i⟩
    cases s
    · exact contDiff_const
    · exact hct.smul contDiff_const
  let M (j : Bool × Fin 3) (l : List Space) :=
    finiteMultiplierTrace (A j) (hAs j) (b j) (hb j) m l (hL j l)
  have hM (j : Bool × Fin 3) (l : List Space) (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
      M j l t = spatialOrderedMultiplier (hAs j t) (b j) (hb j t) l :=
    finiteMultiplierTrace_apply (A j) (hAs j) (b j) (hb j) m l (hL j l) hl t
  let U (j : Bool × Fin 3) (l : List Space) : Trace T CSpatialL2 :=
    ⟨fun t => spatialWeakOrderedProduct (fun k => M j k t) (fun k => V j k t) l,
      continuous_spatialWeakOrderedProduct (M j) (V j) l⟩
  have hUval (j : Bool × Fin 3) (t : Icc (0:ℝ) T) :
      U j [] t = spatialOrderedMultiplier (hAs j t) (b j) (hb j t) [] (V j [] t) := by
    change spatialWeakOrderedProduct (fun l => M j l t) (fun l => V j l t) [] = _
    rw [spatialWeakOrderedProduct_nil,hM j [] (Nat.zero_le _)]
  refine ⟨U,?_,?_,?_⟩
  · intro j t l e hl
    change IsSpatialWeakDerivative e (orderedJetProduct (fun k => M j k t) (fun k => V j k t) l)
      (orderedJetProduct (fun k => M j k t) (fun k => V j k t) (e::l))
    apply orderedJetProduct_weakDerivative (fun k => M j k t) (fun k => V j k t) l e e
    intro p hp
    have hLen := derivativePartitions_length hp
    rw [hM j p.1 (by omega),hM j (e::p.1) (by simp only [List.length_cons]; omega),add_comm]
    exact ((hJets t p.2 e (by omega)).compLpL (P j)).spatialOrderedMultiplier
      (hAs j t) (b j) (hb j t) p.1
  · intro j
    rw [hUval]
    have h0 : V j [] (leftEndpoint hT.le) = 0 := by
      change (P j).compLpL 2 (volume : Measure Space) (E [] (leftEndpoint hT.le)) = 0
      rw [hE,Y.zero_trace,map_zero]
    rw [h0,map_zero]
  · intro j t
    rw [hUval]
    let u := V j [] t
    let a (x : Space) := A j t x
    have ha : MemLp a ⊤ (volume : Measure Space) :=
      memLp_top_of_bound ((hAs j t).continuous.aestronglyMeasurable) (b j [])
        (Eventually.of_forall (hb j t []))
    rw [spatialOrderedMultiplier_nil _ _ _ ha]
    have hu : (u : Space → ℂ) =ᵐ[volume] fun x => P j (Y.state.kineticPair (t,x)) := by
      change ((P j).compLpL 2 (volume : Measure Space) (E [] t) : Space → ℂ) =ᵐ[volume] _
      rw [hE]
      exact ((P j).coeFn_compLpL (Y.energyTrace t)).trans
        ((Y.trace_rep t).symm.mono fun x hx => congrArg (P j) hx)
    filter_upwards [spatialCoefficientL2_ae ha u,hu] with x h₁ h₂
    rw [h₁,h₂]
    rcases j with ⟨s,i⟩
    cases s
    · rfl
    · change c (t,x) • ((Y.state.p (t,x)):ℂ) = ((c (t,x)*Y.state.p (t,x)):ℂ)
      simp [Complex.real_smul]

set_option maxHeartbeats 16000000 in
theorem exists_jacobiBesselValue_continuousTraceJets
    {T a R : ℝ} {v : SpaceTime → Space} (i : Fin 3) (m : ℕ)
    (U : Bool × Fin 3 → Trace T CSpatialL2)
    (V : Bool × Fin 3 → List Space → Trace T CSpatialL2)
    (hV : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => V j l t))
    (hV₀ : ∀ j t, V j [] t = besselGradientL2 j.2 (U j t)) :
    let A (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    ∀ (hA : ∀ j t, ContDiff ℝ ∞ (A j t)) (b : Bool × Fin 3 → List Space → ℝ)
      (hb : ∀ j t l x, ‖orderedDerivative l (A j t) x‖ ≤ b j l),
    (∀ j (l : List Space), l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0,
      ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
        ‖orderedDerivative l (A j t) x-orderedDerivative l (A j s) x‖ ≤ ε) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => G l t)) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j t)) x).re := by
  intro A hA b hb hMod
  let C (j : Bool × Fin 3) (l : List Space) :=
    finiteMultiplierTrace (A j) (hA j) (b j) (hb j) m l (hMod j l)
  have hC (j : Bool × Fin 3) (l : List Space) (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
      C j l t = spatialOrderedMultiplier (hA j t) (b j) (hb j t) l :=
    finiteMultiplierTrace_apply (A j) (hA j) (b j) (hb j) m l (hMod j l) hl t
  let W (j : Bool × Fin 3) (l : List Space) : Trace T CSpatialL2 :=
    ⟨fun t => spatialWeakOrderedProduct (fun k => C j k t) (fun k => V j k t) l,
      continuous_spatialWeakOrderedProduct (C j) (V j) l⟩
  have hW (j : Bool × Fin 3) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun l => W j l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e (orderedJetProduct (fun k => C j k t) (fun k => V j k t) l)
      (orderedJetProduct (fun k => C j k t) (fun k => V j k t) (e::l))
    apply orderedJetProduct_weakDerivative (fun k => C j k t) (fun k => V j k t) l e e
    intro p hp
    have hLen := derivativePartitions_length hp
    rw [hC j p.1 (by omega),hC j (e::p.1) (by simp only [List.length_cons]; omega),add_comm]
    exact (hV j t p.2 e (by omega)).spatialOrderedMultiplier (hA j t) (b j) (hb j t) p.1
  let S (l : List Space) : Trace T CSpatialL2 :=
    ⟨fun t => ∑ j, W j l t, continuous_finsetSum _ (fun j _ => (W j l).continuous)⟩
  let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let G (l : List Space) : Trace T ScalarL2 :=
    P.compLeftContinuous ℝ (Icc (0:ℝ) T) (S l)
  refine ⟨G,?_,?_⟩
  · intro t l e hl
    have hS : IsSpatialWeakDerivative e (S l t) (S (e::l) t) := by
      intro φ
      simp only [S,ContinuousMap.coe_mk,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hW j t l e hl φ)
    exact hS.compLpL Complex.reCLM
  · intro t
    have hWa (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        W j [] t x = A j t x (besselGradientL2 j.2 (U j t) x) := by
      change ∀ᵐ x ∂(volume : Measure Space),
        spatialWeakOrderedProduct (fun l => C j l t) (fun l => V j l t) [] x = _
      rw [spatialWeakOrderedProduct_nil,hC j [] (Nat.zero_le _),hV₀ j t,spatialOrderedMultiplier]
      exact spatialCoefficientL2_ae _ _
    have hSa : ∀ᵐ x ∂(volume : Measure Space), S [] t x = ∑ j : Bool × Fin 3, W j [] t x :=
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Bool × Fin 3 => W j [] t)
    filter_upwards [Complex.reCLM.coeFn_compLpL (S [] t),hSa,ae_all_iff.mpr hWa] with x hx he hTerms
    change P (S [] t) x = _
    rw [hx,he,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hTerms j]
    simp [A]

set_option maxHeartbeats 19000000 in
theorem AcousticDriveSolution.exists_jacobiBessel_sourceTrace
    {T a R : ℝ} {hT : 0 < T} (hR : 0 < R)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (hcS : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ∀ x, |c (t,x)| ≤ C)
    (hc : ∀ t ∈ Icc 0 T, Continuous (fun x : Space => c (t,x))) {Lc : ℝ≥0}
    (hLc : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Space, |c (t,x)-c (s,x)| ≤ Lc*dist t s)
    (i : Fin 3) (m : ℕ) (U : Bool × Fin 3 → List Space → Trace T CSpatialL2)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let A (j : Bool × Fin 3) (z : SpaceTime) :=
      jacobiBesselValueCoefficient a R v i j z • ContinuousLinearMap.id ℝ ℂ
    let V (j : Bool × Fin 3) (z : SpaceTime) : ℝ :=
      if j.1 then c z*Y.state.p z else Y.state.q z j.2
    (∀ j, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      U j [] (projIcc 0 T hT.le t) x = (V j (t,x):ℂ)) →
    MemLp c ∞ μ → MemLp (fun z => (c z)⁻¹) ∞ μ → MemLp v ∞ μ →
    MemLp γ ∞ μ → MemLp (timePartial c) ∞ μ → MemLp (spatialGradient c) ∞ μ →
    MemLp (fun z => scalarFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) 2 μ →
    ∀ {A₀ A₁ : ℝ}, 0 ≤ A₀ → 0 ≤ A₁ →
    (∀ j z, z ∈ Set.Icc 0 T ×ˢ (univ : Set Space) → ‖A j z‖ ≤ A₀) →
    (∀ j z, z ∈ Set.Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A j) z‖ ≤ A₁) →
    ∀ (b : Bool × Fin 3 → List Space → ℝ) (L : Bool × Fin 3 → List Space → ℝ≥0),
    (∀ j (t : Set.Icc (0:ℝ) T) l x,
      ‖orderedDerivative l (fun y => A j (t,y)) x‖ ≤ b j l) →
    (∀ j l (t s : Set.Icc (0:ℝ) T) x,
      ‖orderedDerivative l (fun y => A j (t,y)) x-orderedDerivative l (fun y => A j (s,y)) x‖ ≤
        L j l*dist t s) →
    ∃ (H : H1 (E := ScalarL2) T) (G : List Space → Trace T ScalarL2),
      G [] = trace hT H ∧
      (∀ t : Set.Icc (0:ℝ) T, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t)) ∧
      (∀ t : Set.Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      trace hT H (leftEndpoint hT.le) = 0 := by
  intro τ μ γ A V hRep hcInf hcInv hvInf hγ hdt hdx hFlux A₀ A₁ hA₀ hA₁ hAt hAdt b L hB hL
  have hBessel := Y.exists_besselComponentGraphs hcS hC hc hLc hcInf hcInv hvInf hγ hdt hdx hFlux
  rcases hBessel with ⟨X,Q,U₁,U₂,hMass,hGraphs,_⟩
  let Ξ (j : Bool × Fin 3) : H1 (E := CSpatialL2) T := if j.1 then X j.2 else Q j.2
  let u (j : Bool × Fin 3) := if j.1 then U₁ else U₂ j.2
  have hu (j : Bool × Fin 3) : ∀ᵐ t ∂τ, (fun x => V j (t,x)) =ᵐ[volume] u j t := by
    rcases j with ⟨k,j⟩
    cases k
    · simpa [τ,u,V] using (hGraphs j).1
    · simpa [τ,u,V] using hMass
  have hΞ (j : Bool × Fin 3) : (Ξ j : Graph T CSpatialL2).fst =
      ((besselGradientL2 j.2).comp complexifySpatialL2).compLpL 2 τ (u j) := by
    rcases j with ⟨k,j⟩
    cases k
    · simpa [Ξ,u] using (hGraphs j).2.2.1
    · simpa [Ξ,u] using (hGraphs j).2.1
  have hMap (j : Bool × Fin 3) : (Ξ j : Graph T CSpatialL2).fst =
      (besselGradientL2 j.2).compLpL 2 τ (traceToLp hT.le (U j [])) := by
    rw [hΞ]
    apply Lp.ext
    filter_upwards [((besselGradientL2 j.2).comp complexifySpatialL2).coeFn_compLpL (u j),
      (besselGradientL2 j.2).coeFn_compLpL (traceToLp hT.le (U j [])),
      traceToLp_ae hT.le (U j []),hu j,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,hRep j]
      with t hleft hright htrace hut ht hPhysical
    rw [hleft,hright,htrace,traceExtension,projIcc_of_mem _ (Ioc_subset_Icc_self ht)]
    change besselGradientL2 j.2 (complexifySpatialL2 (u j t)) =
      besselGradientL2 j.2 (U j [] ⟨t,Ioc_subset_Icc_self ht⟩)
    congr 1
    apply Lp.ext
    have hC' := Complex.ofRealCLM.coeFn_compLpL (u j t)
    rw [projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)] at hPhysical
    filter_upwards [hC',hut,hPhysical] with x hx hx' hax
    change Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (u j t) x = _
    rw [hx,← hx',hax] <;> rfl
  have hGraph := exists_real_jacobiBesselValue_graph hT hR hv i X Q
    (fun j => (hGraphs j).2.2.2.1) (fun j => (hGraphs j).2.2.2.2)
    hA₀ hA₁ hAt hAdt
  rcases hGraph with ⟨H,hY,hY₀⟩
  have hTrace := exists_jacobiBesselValue_traceJets hT hR hv i m U hU h₀ b L hB hL
  rcases hTrace with ⟨G,hG,hGval,_,_⟩
  have hH : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (H : Graph T ScalarL2).fst t x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        (((Ξ j : Graph T CSpatialL2).fst t) x).re := by
    filter_upwards [hY] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j _
    rcases j with ⟨k,j⟩
    cases k <;> rfl
  exact ⟨H,G,jacobiBesselValue_trace_eq_of_graph hT i (fun j => U j []) Ξ hMap H (G []) hH hGval,
    hG,hGval,hY₀⟩

end ChaplyginBlowup.Acoustic
