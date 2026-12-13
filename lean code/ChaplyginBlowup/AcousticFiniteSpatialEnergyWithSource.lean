import ChaplyginBlowup.AcousticWeightedSourceCostL2
import ChaplyginBlowup.AcousticFiniteSpatialEnergy

/-! Source-budget form of the zero-initial acoustic estimate (3.65).
The fields and commutators are those of the given weak equations.
The radial fourth-moment factor remains explicit; no extra smallness
of the combined envelope is assumed here. This internal estimate does
not by itself construct the source budgets or higher regularity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Dyadic Helmholtz

set_option maxHeartbeats 19000000 in
/-- The actual lower-order remainder costs on the original finite-time
background feed the same-order energy estimate with explicit growth. -/
theorem exists_weak_acousticSpatial_energy_with_explicit_growth_finite_background {a b ν : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {T R α : ℝ} (hT : 0 < T) (hR : 0 < R) (n : ℕ)
      {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ} {b₀ : ℝ}
      (U : List Space → Variables ℝ) (E : List Space → Trace T EnergySpace)
      (G : List Space → SpaceTime → ℝ) (P : List Space → Variables ℝ),
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let I := Ioo (0:ℝ) T
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let D := Fin (n+1) → Fin 3
    let w (i : D) := List.ofFn fun j => axis (i j)
    let W (i : D) := U (w i)
    let B₁ (i : D) := weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
    let H (i : D) (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
    let e (i : D) := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
    let K (i : D) := extendTime I (fun z => -(velocitySkew v z) ((W i).q z))
    let g (z : SpaceTime) := conjugatingLogGradient α R z.2
    let L (i : D) (z : SpaceTime) := conjugatingPressureSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    (∀ l, l.length = n+1 → (U l).Sobolev τ) →
    (∀ i, MemLp (W i).kineticPair 2 μ) →
    (∀ i, E (w i) (leftEndpoint hT.le) = 0) →
    (∀ i (t : Icc (0:ℝ) T), (fun x => (W i).kineticPair (t,x)) =ᵐ[volume] E (w i) t) →
    ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) (Prod.fst ⁻¹' I)) →
    (∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' I)) →
    (∀ (i : Fin 3) (k : List Space), k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I)) →
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    Measurable c → (∀ t, 0 < c (t,0)) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ Icc 0 T, ∀ x, a ≤ c (t,x) ∧ c (t,x) ≤ b ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
    (∀ t ∈ I, ∀ x, v (t,-x) = -v (t,x)) →
    (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖ ∧ ‖γ (t,x)‖ ≤ B ‖x‖) →
    Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) → (∀ r ≥ 0, B r ≤ b₀) →
    eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    WeakBalanceOn I (U []).p (fun z => vectorFlux (c z) (v z) ((U []).q z) ((U []).p z)) (G []) →
    WeakBalanceOn I (U []).potential 0
      (fun z => scalarFlux (c z) (v z) ((U []).q z) ((U []).p z)+(P []).potential z) →
    (∀ l e, l.length < n+1 →
      IsSlabWeakSpatialDerivative I e (U l).p (U (e::l)).p ∧
      IsSlabWeakSpatialDerivative I e (U l).potential (U (e::l)).potential ∧
      IsSlabWeakSpatialDerivative I e (G l) (G (e::l)) ∧
      IsSlabWeakSpatialDerivative I e (P l).potential (P (e::l)).potential ∧
      ∀ d : Fin 3, IsSlabWeakSpatialDerivative I e (fun z => (U l).q z d) (fun z => (U (e::l)).q z d)) →
    (∀ i, MemLp (weakAcousticScalarCommutator c v U (w i)) 2 μ) →
    (∀ i, MemLp (B₁ i+H i) 2 μ) →
    ∀ (J H' : D → SpaceTime → Space),
    (∀ i, (P (w i)).Sobolev τ ∧ IsMassSource τ ρ (J i) (P (w i))) →
    (∀ i, J i =ᵐ[μ] K i+L i+H' i) →
    ∀ (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (S : D → ℝ → HilbertSpatialL2 ℝ) (s : D → TimeL2 T ℝ),
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      G (w i) (t,x) = X (w i) t x+
        weightedScalarOperator α R c γ v (t,x) ((W i).p (t,x),(W i).q (t,x))+S i t x) →
    (∀ i, ∀ᵐ t ∂τ, ‖S i t‖ ≤ ‖s i t‖) →
    (∀ i, AEStronglyMeasurable (G (w i)+e i) μ) →
    ∀ {Cflux Cext Ccomm Cpressure : ℝ},
    0 ≤ Cflux → 0 ≤ Cext → 0 ≤ Ccomm → 0 ≤ Cpressure →
    (∀ i, MemLp (H i) 2 μ ∧ lpNorm (H i) 2 μ ≤ 12*Cflux) →
    (∀ i, MemLp (e i) 2 μ ∧ lpNorm (e i) 2 μ ≤ 6*Cflux) →
    (∀ i, MemLp (H' i) 2 μ ∧ ordinaryNorm τ (H' i) ≤ ENNReal.ofReal Cpressure) →
    (∀ i, ‖X (w i)‖ ≤ Cext) → (∀ i, ‖s i‖ ≤ Ccomm) →
    let amp := 2+3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    let rate := (b+a⁻¹+massEstimateConstant*(b+b^3))*(|α|/2)/R
    let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
    let M := C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)
    let cost := (3:ℝ)^(n+1)*(Real.sqrt T*(Cext+6*Cflux+Ccomm)+
      massEstimateConstant*(Cpressure+Real.sqrt T*(12*Cflux)))
    ((⨆ t : Icc 0 T, familyKineticSliceNorm W t)+localEnergy τ (componentNorm fun i => (W i).size) ≤
      ENNReal.ofReal M*ENNReal.ofReal cost) ∧
      ∀ i, ‖E (w i)‖ ≤ M*cost := by
  obtain ⟨δ,C,hδ,hC,hEnergy⟩ := weak_acousticSpatial_energy_finite_background ha hab hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T R α hT hR n c γ v B b₀ U E G P τ μ I ρ D w W B₁ H e K g L
    hU hU₂ hE₀ hE hc hv hSpatial hρWord hcWord hvWord hγ mc hOrigin hρ hBounds hOdd htD hxD mB hMono hB hB₀ hEnv hB₄
    hMass hPotential hDer hB₂ hH₂ J H' hPressure hJ X S s hGS hS hG
    Cflux Cext Ccomm Cpressure hCflux hCext hCcomm hCpressure hH he hH' hX hs amp rate L4 M cost
  have hTime : ∀ᵐ t ∂τ, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have mγ := continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Ioo hTime hγ
  have hvI := hv.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ))
  have mv := continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Ioo hTime hvI.continuousOn
  have mg : AEStronglyMeasurable g μ :=
    ((conjugatingLogGradient_contDiff α hR).continuous.comp continuous_snd).aestronglyMeasurable
  have hResidual (i : D) : AEStronglyMeasurable (G (w i)+e i-
      extendTime I (fun z => 2*γ z*(W i).p z)-
      (fun z => conjugatingScalarSource (c z) ((W i).p z) (v z) ((W i).q z) (g z))) μ := by
    have hi : (W i).Sobolev τ := hU (w i) (by simp [w])
    have mS : AEStronglyMeasurable (extendTime I (fun z => 2*γ z*(W i).p z)) μ :=
      ((aestronglyMeasurable_const.mul mγ).mul hi.p_meas).indicator
        (measurableSet_Ioo.preimage measurable_fst)
    have mf : AEStronglyMeasurable
        (fun z => conjugatingScalarSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)) μ := by
      unfold conjugatingScalarSource
      exact ((mv.inner mg).mul hi.p_meas).sub
        ((mc.inv.aestronglyMeasurable (μ := μ)).mul (mg.inner hi.q_meas))
    exact ((hG i).sub mS).sub mf
  have hOrd := ordinary_weightedAcousticSourceCost_le_of_timeL2_commutator (a := α) (R := R)
    hT.le hCflux hCext hCcomm hCpressure n c γ v U G X S s H'
    hH he hResidual hH' hGS hS hX hs
  have hEst := hEnergy (α := α) hT hR n (γ := γ) (B := B) U E G P hU hU₂ hE₀ hE hc hv hSpatial hρWord hcWord hvWord hγ mc hOrigin hρ
    hBounds hOdd htD hxD mB hMono hB hB₀ hEnv hB₄ hMass hPotential hDer hB₂ hH₂
    (fun i => (hH i).1) hG J H' hPressure hJ (fun i => (hH' i).1)
    (ENNReal.ofReal cost) ENNReal.ofReal_ne_top hOrd
  have hCost : 0 ≤ cost := by
    have hcMass := massEstimateConstant_pos.le
    dsimp only [cost]
    positivity
  refine ⟨hEst.1,?_⟩
  intro i
  simpa only [ENNReal.toReal_ofReal hCost] using hEst.2 i

end ChaplyginBlowup.Acoustic
