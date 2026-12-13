import ChaplyginBlowup.AcousticDifferentiatedSources
import ChaplyginBlowup.AcousticOrdinaryDifferentiatedRemainder
import ChaplyginBlowup.AcousticOrderedEnergyReadout

/-! The differentiated acoustic energy estimate uses the original
kinetic traces and pressure. Local-energy absorption applies to the
three exact principal sources and leaves only ordinary source costs. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Dyadic Helmholtz

set_option maxHeartbeats 6100000 in
theorem radial_acousticFlux_growth_le {T R a b α K Q L : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hTR : T ≤ R) (ha : 0 < a) (hab : a ≤ b)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hMoment : T*L^(4/3:ℝ) ≤ Q) (n : ℕ) :
    let A₁ := 3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)
    let A₂ := (b+a⁻¹+massEstimateConstant*(b+b^3))*(|α|/2)
    let amp := 2+A₁*((n:ℝ)+1)
    let A := 2+A₁+A₂
    K*Real.exp (K*T*amp^(4/3:ℝ)*L^(4/3:ℝ)+K*T*(A₂/R)) ≤
      K*Real.exp (K*(A^(4/3:ℝ)*Q+A)*((n:ℝ)+1)^(4/3:ℝ)) := by
  intro A₁ A₂ amp A
  have hb : 0 ≤ b := ha.le.trans hab
  have hMass := massEstimateConstant_pos.le
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAmp : 0 ≤ amp := by dsimp only [amp]; positivity
  have hOne : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hAmp' : amp ≤ A*((n:ℝ)+1) := by
    calc
      _ ≤ 2*((n:ℝ)+1)+A₁*((n:ℝ)+1) := add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ) ≤ 2)) le_rfl
      _ = (2+A₁)*((n:ℝ)+1) := by ring
      _ ≤ A*((n:ℝ)+1) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (by positivity)
  have hRate : A₂/R ≤ A/R :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 2+A₁)) hR.le
  exact radial_acoustic_order_growth_le n hT hR hTR hA hL hQ hK hAmp hAmp' hRate hMoment

set_option maxHeartbeats 7000000 in
/-- Collect the scalar, pressure, and differentiated flux costs in the
ordinary source norm used by the radial acoustic energy estimate. -/
theorem ordinary_acousticCoordinateSourceCost_le {T : ℝ} (m : ℕ)
    (r : (Fin m → Fin 3) → SpaceTime → ℝ)
    (P H : (Fin m → Fin 3) → SpaceTime → Space)
    (hr : ∀ i, AEStronglyMeasurable (r i) ((timeMeasure T).prod volume))
    (hP : ∀ i, AEStronglyMeasurable (P i) ((timeMeasure T).prod volume))
    (hH : ∀ i, AEStronglyMeasurable (H i) ((timeMeasure T).prod volume))
    {L M N : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hRr : ∀ i, ordinaryNorm (timeMeasure T) (r i) ≤ ENNReal.ofReal L)
    (hRP : ∀ i, ordinaryNorm (timeMeasure T) (P i) ≤ ENNReal.ofReal M)
    (hRH : ∀ i, ordinaryNorm (timeMeasure T) (H i) ≤ ENNReal.ofReal N) :
    ordinaryNorm (timeMeasure T) (componentNorm r)+ENNReal.ofReal massEstimateConstant*
        (ordinaryNorm (timeMeasure T) (componentNorm P)+ordinaryNorm (timeMeasure T) (componentNorm H)) ≤
      ENNReal.ofReal ((3:ℝ)^m*(L+massEstimateConstant*(M+N))) := by
  let τ := timeMeasure T
  have hFam {E : Type} [NormedAddCommGroup E] (F : (Fin m → Fin 3) → SpaceTime → E)
      (hF : ∀ i, AEStronglyMeasurable (F i) (τ.prod volume)) (B : ℝ)
      (hBF : ∀ i, ordinaryNorm τ (F i) ≤ ENNReal.ofReal B) :
      ordinaryNorm τ (componentNorm F) ≤ ENNReal.ofReal ((3:ℝ)^m*B) := by
    calc
      _ ≤ ∑ i, ordinaryNorm τ (F i) := ordinaryNorm_componentNorm_le_sum τ F hF
      _ ≤ ∑ _ : Fin m → Fin 3, ENNReal.ofReal B := Finset.sum_le_sum (fun i _ => hBF i)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
        norm_num
  have hC := massEstimateConstant_pos.le
  refine (add_le_add (hFam r hr L hRr) (mul_le_mul_right
    (add_le_add (hFam P hP M hRP) (hFam H hH N hRH)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 21000000 in
theorem weak_acousticSpatial_energy {a b ν : ℝ}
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
    let f (i : D) (z : SpaceTime) := conjugatingScalarSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    let r (i : D) := G (w i)+e i-extendTime I (fun z => 2*γ z*(W i).p z)-f i
    let amp := 2+3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    let rate := (b+a⁻¹+massEstimateConstant*(b+b^3))*(|α|/2)/R
    let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
    (∀ l, l.length = n+1 → (U l).Sobolev τ) →
    (∀ i, MemLp (W i).kineticPair 2 μ) →
    (∀ i, E (w i) (leftEndpoint hT.le) = 0) →
    (∀ i (t : Icc (0:ℝ) T), (fun x => (W i).kineticPair (t,x)) =ᵐ[volume] E (w i) t) →
    ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) →
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    Measurable c → (∀ t, 0 < c (t,0)) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ I, ∀ x, a ≤ c (t,x) ∧ c (t,x) ≤ b ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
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
    (∀ i, MemLp (H i) 2 μ) →
    (∀ i, AEStronglyMeasurable (G (w i)+e i) μ) →
    ∀ (J H' : D → SpaceTime → Space),
    (∀ i, (P (w i)).Sobolev τ ∧ IsMassSource τ ρ (J i) (P (w i))) →
    (∀ i, J i =ᵐ[μ] K i+L i+H' i) →
    (∀ i, MemLp (H' i) 2 μ) →
    ∀ X : ℝ≥0∞, X ≠ ⊤ →
    ordinaryNorm τ (componentNorm r)+ENNReal.ofReal massEstimateConstant*
      (ordinaryNorm τ (componentNorm H')+ordinaryNorm τ (componentNorm H)) ≤ X →
    let M := C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)
    ((⨆ t : Icc 0 T, familyKineticSliceNorm W t)+localEnergy τ (componentNorm fun i => (W i).size) ≤
      ENNReal.ofReal M*X) ∧
      ∀ i, ‖E (w i)‖ ≤ M*X.toReal := by
  classical
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_ordered_acoustic_zeroTrace_energy ha hab hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T R α hT hR n c γ v B b₀ U E G P τ μ I ρ D w W B₁ H e K g L f r amp rate L4
    hU hU₂ hE₀ hE hc hv hγ mc hOrigin hρ hBounds hOdd htD hxD mB hMono hB hB₀ hEnv hB₄
    hMass hPotential hDer hB₂ hH₂ hH hG J H' hPressure hRaw hH' X hX hCost M
  letI : MeasurableSpace D := ⊤
  letI : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
  have hTime : ∀ᵐ t ∂τ, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hOrigin t)
  have hOI : I ×ˢ (univ : Set Space) = Prod.fst ⁻¹' I := by ext z; simp
  have hm (i : D) : MemLp (W i).kinetic 2 μ := by
    have he : (fun z => ‖(W i).kineticPair z‖) = (W i).kinetic :=
      funext (W i).kineticPair_norm
    exact he ▸ (hU₂ i).norm
  have hKin : MemLp (familyKinetic W) 2 μ := componentNorm_memLp_two (fun i => (W i).kinetic) hm
  have hSlice {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      {q : SpaceTime → K} (hq : MemLp q 2 μ) :
      ∀ᵐ t ∂τ, MemLp (fun x => q (t,x)) 2 (volume : Measure Space) :=
    (l2Slice_ae hq).mono fun _ ht => (Lp.memLp _).ae_eq ht
  have hBnd (z : SpaceTime) (hz : z ∈ I ×ˢ (univ : Set Space)) :
      a ≤ c z ∧ c z ≤ b ∧ ‖v z‖ ≤ b := by
    obtain ⟨hcz,hcmax,hvz⟩ := hBounds z.1 hz.1 z.2
    refine ⟨hcz,hcmax,hvz.trans ?_⟩
    calc
      ν*c z ≤ 1*c z := mul_le_mul_of_nonneg_right hsub.le (ha.le.trans hcz)
      _ ≤ b := by simpa only [one_mul] using hcmax
  obtain ⟨S,V,A,hS,_,_,_,_,_,hSplit⟩ :=
    exists_weak_ordered_acoustic_sources (n := n) (I := I) isOpen_Ioo τ hTime
      U hU hB hB₀ (α := α) ha hab hR
      mc hOrigin mB hMono hρ hc hv hγ hBnd (fun z hz => hxD z.1 hz.1 z.2)
      (hSlice hKin)
  have hCpos (z : SpaceTime) (hz : z ∈ Prod.fst ⁻¹' I) : c z ≠ 0 :=
    (ha.trans_le (hBounds z.1 hz z.2).1).ne'
  let β (l : List Space) := (P l).potential
  have hBal (i : D) := weak_ordered_acoustic_balance_separate_flux isOpen_Ioo (hOI ▸ hc) hCpos
    (hOI ▸ hv) U G β hMass hPotential hDer i
  let Φ (i : D) : Variables ℝ :=
    ⟨0,B₁ i+H i,weakAcousticScalarCommutator c v U (w i)⟩
  have hΦ (i : D) : (Φ i).Sobolev τ :=
    weakAcousticScalarCommutator_sobolev (hOI ▸ hc) (hOI ▸ hv) U
      (fun l e hl => (hDer l e hl).1) (fun l e hl => (hDer l e hl).2.2.2.2) i (hB₂ i) (hH₂ i)
  have hτ : (volume : Measure ℝ).restrict I ≤ τ :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  have hFlux (i : D) : (Φ i).q =ᵐ[μ] extendTime I (B₁ i)+H i := by
    filter_upwards [ae_on_time_cylinder measurableSet_Ioo hTime] with z hz
    change B₁ i z+H i z = extendTime I (B₁ i) z+H i z
    rw [extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz.1)]
  obtain ⟨O,hO,hOrd⟩ := exists_acousticOrderedRemainder_balances τ measurableSet_Ioo hτ
    hρ₀ mc.inv hρ U G β (fun i => (hBal i).1) (fun i => (hBal i).2)
    (fun i => P (w i)) Φ S V A (fun i => (hPressure i).1) hΦ
    (fun i => (hS i).1) (fun i => (hS i).2.1) (fun i => (hS i).2.2.1)
    (fun i => (hS i).2.2.2.1) (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    J K L (fun i => extendTime I (B₁ i)) H' H (fun i => (hPressure i).2)
    (fun i => (hS i).2.2.2.2.2.2.2.1) (fun i => (hS i).2.2.2.2.2.2.2.2.1)
    (fun i => (hS i).2.2.2.2.2.2.1) hRaw hFlux (fun i => (hH' i).1) (fun i => (hH i).1) hG
    (fun i => hSlice (hH' i)) (fun i => hSlice (hH i))
  have hOrdX : ordinaryNorm τ (familyKinetic O) ≤ X := by
    refine hOrd.trans ?_
    have hr : (fun i : D => G (w i)+e i-(V i).p-(A i).p) = r := by
      funext i
      rw [(hS i).2.2.2.2.1,(hS i).2.2.2.2.2.1] <;> rfl
    change ordinaryNorm τ (componentNorm (fun i : D => G (w i)+e i-(V i).p-(A i).p))+
      ENNReal.ofReal massEstimateConstant*(ordinaryNorm τ (componentNorm H')+
        ordinaryNorm τ (componentNorm H)) ≤ X
    rwa [hr]
  have hAmp : 0 ≤ amp := by dsimp only [amp]; positivity
  have hRate : 0 ≤ rate := by
    have hb : 0 ≤ b := ha.le.trans hab
    have hM := massEstimateConstant_pos.le
    dsimp only [rate]
    positivity
  have hBnd' : ∃ k : ℝ, 0 ≤ k ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ k :=
    ⟨b₀,(hB 0).trans (hB₀ 0 le_rfl),fun r hr => hB₀ r (le_of_lt hr)⟩
  have hAll := hEst hT hAmp hRate W O (fun i => S i+V i+A i) (fun i => E (w i))
    (fun i => hU (w i) (by simp [w]))
    (fun i => (hO i).1) hE₀ hE hc hv (fun i => (hO i).2.1) (fun i => (hO i).2.2)
    hBounds hOdd htD (fun t ht x => ⟨(hxD t ht x).1,(hxD t ht x).2.1⟩)
    mB hMono hB hEnv hB₄ hBnd' (by
      intro t ht k hk σ
      have hσ : σ ≤ τ := by
        rw [show τ = (volume : Measure ℝ).restrict (Icc 0 T) from restrict_Ioc_eq_restrict_Icc]
        exact Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2)
      exact hSplit σ hσ k hk) X hX hOrdX
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨hAll,?_⟩
  intro i
  apply norm_kineticTrace_le_familyPeak (mul_nonneg hM ENNReal.toReal_nonneg)
    W (fun j => E (w j)) hE _ i
  rw [ENNReal.ofReal_mul hM,ENNReal.ofReal_toReal hX]
  exact (le_add_of_nonneg_right bot_le).trans hAll

end ChaplyginBlowup.Acoustic
