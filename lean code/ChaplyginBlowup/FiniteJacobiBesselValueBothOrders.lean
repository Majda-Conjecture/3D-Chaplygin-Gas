import ChaplyginBlowup.FiniteJacobiBesselValueSameSource
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Both orders of the actual value source use the same trace. The
higher coefficient norm is paired with the fixed low acoustic trace. -/

noncomputable section

open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev
local notation "μ" => (volume : Measure Space)
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 18000000 in
theorem exists_finiteJacobiBesselValue_trace_twoOrders_of_background_slices {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P →
    ∀ {v : SpaceTime → Space} {ρ c γ : SpaceTime → ℝ},
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[μ] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[μ] fun x => γ (t,x)) →
    ∀ (U : Bool × Fin 3 → List Space → Trace T L²c),
    (∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t)) →
    (∀ j, U j [] (leftEndpoint hT.le) = 0) →
    ∀ (W : Fin 3 → TimeL2 T L²c) (Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c) (G : MassSlabL2 T ρ),
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, (W i t x).re = G (t,x) i) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j) []) t = Z t) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j) []) t = Q j t) →
    let A (i j : Fin 3) (t : ℝ) (x : Space) : ℂ :=
      (jacobiBesselValueCoefficient a R v i (true,j) (t,x):ℝ)
    let g (i : Fin 3) (t : ℝ) (x : Space) : ℂ :=
      (jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℝ)
    ∀ (hA : ∀ t i j, MemLp (A i j t) ⊤ μ) (hg : ∀ t i, MemLp (g i t) ⊤ μ),
    (∀ i, ∀ᵐ t ∂timeMeasure T, W i t =
      (∑ j, scalarCoefficientL2 (hA t i j) (besselGradientL2 j (Z t)))+
        scalarCoefficientL2 (hg t i) (besselDivergenceL2 (fun j => Q j t))) →
    ∀ {U₀ U₁ : ℝ}, 0 ≤ U₀ → 0 ≤ U₁ →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ U₀) →
    (∀ j t k, k ≤ n → spatialWordMaximum (fun l => U j l t) k ≤ U₁) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k Bg Γ E
    let S (k : ℕ) := C*acousticFeedbackDerivativeFactor a P k*((3:ℝ)^(k+1)*H k)
    let B (k : ℕ) := |a| * (2:ℝ)^((k+1)^2)
    ∃ V : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, traceExtension hT.le (V []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize V b‖ ≤
        (2:ℝ)^(2*(b+1))*K*(S (b+1)*U₀+(S b+B (b+1))*U₀) ∧
      ‖spatialSobolevTraceSize V (n+1)‖ ≤
        (2:ℝ)^(2*(n+1))*K*(S (n+1)*U₀+(S b+B (n+1))*U₁) := by
  obtain ⟨C,hC,hCoeff⟩ := exists_finiteJacobiStaticCoefficient_wordLp basis
  obtain ⟨K,hK,hTrace⟩ := exists_finiteJacobiBesselValue_sameSourceTrace_slices
  refine ⟨C,K,hC,hK,?_⟩
  intro T a R P hT hR hP v ρ c γ I hv hc hγ hRange b n hb hbn Bg Γ E hBg hΓ hBg₀ hΓ₀
    U hU hUzero W Z Q G hW hZ hQ A g hA hg hWG U₀ U₁ hU₀ hU₁ hUL hUH H S B
  let L := WithLp.sndL 2 ℝ ℝ Space
  let V (l : List Space) : Trace T (HilbertSpatialL2 Space) :=
    (L.compLpL 2 μ).compLeftContinuous ℝ I (Bg l)
  have hV (t : I) : HasSpatialWeakDerivativesTo (n+3) (fun l => V l t) :=
    fun l e hl => (hBg t l e hl).compLpL L
  have hVrep (t : I) : ∀ᵐ x ∂μ, V [] t x = v (t,x) := by
    filter_upwards [L.coeFn_compLpL (Bg [] t),hBg₀ t] with x hx hy
    change V [] t x = L (Bg [] t x) at hx
    rw [hx,hy]
    rfl
  have hvS (t : I) := hv t
  have hS (k : ℕ) : 0 < S k := by
    dsimp only [S,H,weightedInverseBackgroundSobolevNorm,acousticFeedbackDerivativeFactor]
    positivity
  have hCoeffWord {k : ℕ} (hk : 0 < k) (hkn : k ≤ n+1) (i j : Fin 3) (t : I)
      (l : List (Fin 3)) (hl : l.length ≤ k) :
      lpNorm (orderedDerivative (l.map axis) (fun x =>
        jacobiBesselValueCoefficient a R v i (true,j) (t,x))) 2 μ ≤ S k := by
    have h := (hCoeff (a := a) (zero_lt_one.trans_le hR) hP c γ v k hk hRange hc hvS hγ Bg Γ E
      (fun t l e hl => hBg t l e (by omega)) (fun t l e hl => hΓ t l e (by omega)) hBg₀ hΓ₀ i j t l hl).2
    have hR' : max 1 R⁻¹ = 1 := max_eq_left ((inv_le_one₀ (zero_lt_one.trans_le hR)).mpr hR)
    simpa only [hR',one_pow,one_mul,H,S] using h
  have hWeight {k : ℕ} (i j : Fin 3) (t : I) (l : List (Fin 3)) (hl : l.length ≤ k) (x : Space) :
      ‖orderedDerivative (l.map axis) (fun x =>
        jacobiBesselValueCoefficient a R v i (false,j) (t,x)) x‖ ≤ B k := by
    let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    let w := conjugatingLogGradient a R
    have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun x => by
      change ‖x i‖ ≤ 1*‖x‖
      simpa only [one_mul] using PiLp.norm_apply_le x i
    have hw := conjugatingLogGradient_contDiff a (zero_lt_one.trans_le hR)
    obtain ⟨K,hK,hExact⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a (zero_lt_one.trans_le hR)
    have hl' : ∀ e ∈ l.map axis, ‖e‖ ≤ 1 := by
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      simp [axis,PiLp.norm_single]
    change ‖orderedDerivative (l.map axis) (p ∘ w) x‖ ≤ B k
    rw [orderedDerivative_map isOpen_univ _ p hw.contDiffOn (mem_univ x)]
    refine ((p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans ((hK _ x).trans ?_)
    rw [hExact _ hl',List.length_map]
    have hRe : (R⁻¹)^(l.length+1) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hR))
      ((inv_le_one₀ (zero_lt_one.trans_le hR)).mpr hR)
    have hLen : (l.length+1)^2 ≤ (k+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hl) _
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hRe)
      (pow_le_pow_right₀ (by norm_num) hLen) (by positivity) (abs_nonneg _)
  have build (k : ℕ) (hbk : b ≤ k) (hkn : k ≤ n) {M : ℝ} (hM : 0 ≤ M)
      (hCap : ∀ j t l, l ≤ k → spatialWordMaximum (fun w => U j w t) l ≤ M) :=
    hTrace hT hR hv hb hbk V (fun t l e hl => hV t l e (by omega)) hVrep U
      (fun j t l e hl => hU j t l e (hl.trans_le hkn)) hUzero W Z Q G hW hZ hQ hA hg hWG
      (hS b) (hS (k+1)).le hU₀ hM (by dsimp only [B]; positivity)
      (fun i j t l hl => hCoeffWord (by omega) (by omega) i j t l hl)
      (fun i j t l hl => hCoeffWord (by omega) (by omega) i j t l hl)
      (fun i j t l hl x => hWeight i j t l hl x) hUL hCap
  obtain ⟨F,hF,hF₀,hFR,hTop⟩ := build n hbn le_rfl hU₁ hUH
  obtain ⟨F₀,hF₀w,_,hF₀R,hFixed⟩ := build b le_rfl hbn hU₀ hUL
  have hSame : F [] = F₀ [] := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (F []),traceToLp_ae hT.le (F₀ []),hFR,hF₀R]
      with t h₁ h₂ h₃ h₄
    apply Lp.ext
    rw [h₁,h₂]
    filter_upwards [h₃,h₄] with x hx hy
    exact hx.trans hy.symm
  have hNorm : spatialSobolevTraceSize F b = spatialSobolevTraceSize F₀ b := by
    apply ContinuousMap.ext
    intro t
    change Real.sqrt (∑ k ∈ range (b+1), (b.choose k:ℝ)*
      ∑ d : Fin k → Fin 3, ‖F ((List.ofFn d).map axis) t‖^2) =
      Real.sqrt (∑ k ∈ range (b+1), (b.choose k:ℝ)*
      ∑ d : Fin k → Fin 3, ‖F₀ ((List.ofFn d).map axis) t‖^2)
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro k hk
    apply congrArg ((b.choose k:ℝ)*·)
    apply sum_congr rfl
    intro d _
    let l := (List.ofFn d).map axis
    have hl : l.length ≤ b := by simpa only [l,List.length_map,List.length_ofFn] using
      (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact congrArg (fun w : TimeSobolev.SpatialL2 => ‖w‖^2) ((hF t).eq_of_base (hF₀w t)
      (congrArg (fun w : Trace T TimeSobolev.SpatialL2 => w t) hSame) l (hl.trans (by omega)) (hl.trans (Nat.le_succ _)))
  refine ⟨F,hF,hF₀,hFR,?_,hTop⟩
  rw [hNorm]
  exact (norm_spatialSobolevTraceSize_monotone F₀ (Nat.le_succ b)).trans hFixed

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
theorem exists_finiteJacobiBesselValue_trace_twoOrders_of_background {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P →
    ∀ {v : SpaceTime → Space} {ρ c γ : SpaceTime → ℝ},
    let I := Icc (0:ℝ) T
    ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[μ] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[μ] fun x => γ (t,x)) →
    ∀ (U : Bool × Fin 3 → List Space → Trace T L²c),
    (∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t)) →
    (∀ j, U j [] (leftEndpoint hT.le) = 0) →
    ∀ (W : Fin 3 → TimeL2 T L²c) (Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c) (G : MassSlabL2 T ρ),
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, (W i t x).re = G (t,x) i) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j) []) t = Z t) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j) []) t = Q j t) →
    let A (i j : Fin 3) (t : ℝ) (x : Space) : ℂ :=
      (jacobiBesselValueCoefficient a R v i (true,j) (t,x):ℝ)
    let g (i : Fin 3) (t : ℝ) (x : Space) : ℂ :=
      (jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℝ)
    ∀ (hA : ∀ t i j, MemLp (A i j t) ⊤ μ) (hg : ∀ t i, MemLp (g i t) ⊤ μ),
    (∀ i, ∀ᵐ t ∂timeMeasure T, W i t =
      (∑ j, scalarCoefficientL2 (hA t i j) (besselGradientL2 j (Z t)))+
        scalarCoefficientL2 (hg t i) (besselDivergenceL2 (fun j => Q j t))) →
    ∀ {U₀ U₁ : ℝ}, 0 ≤ U₀ → 0 ≤ U₁ →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ U₀) →
    (∀ j t k, k ≤ n → spatialWordMaximum (fun l => U j l t) k ≤ U₁) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k Bg Γ E
    let S (k : ℕ) := C*acousticFeedbackDerivativeFactor a P k*((3:ℝ)^(k+1)*H k)
    let B (k : ℕ) := |a| * (2:ℝ)^((k+1)^2)
    ∃ V : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, traceExtension hT.le (V []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize V b‖ ≤
        (2:ℝ)^(2*(b+1))*K*(S (b+1)*U₀+(S b+B (b+1))*U₀) ∧
      ‖spatialSobolevTraceSize V (n+1)‖ ≤
        (2:ℝ)^(2*(n+1))*K*(S (n+1)*U₀+(S b+B (n+1))*U₁) := by
  obtain ⟨C,K,hC,hK,h⟩ := exists_finiteJacobiBesselValue_trace_twoOrders_of_background_slices basis
  refine ⟨C,K,hC,hK,?_⟩
  intro T a R P hT hR hP v ρ c γ I hv
  have hVs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact h (a := a) (ρ := ρ) (c := c) (γ := γ) hT hR hP hVs

end ChaplyginBlowup.Acoustic
