import ChaplyginBlowup.FiniteJacobiBesselValueFromBackground
import ChaplyginBlowup.FiniteJacobiBesselValueTraceBound
import ChaplyginBlowup.FiniteJacobiStaticCoefficientBudget
import ChaplyginBlowup.AcousticJacobiValueTraceBudget

/-! The continuous value source and the weak double-source equation
use the same solution and the same almost-everywhere representatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev
local notation "μ" => (volume : Measure Space)
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 11000000 in
private theorem jacobiBesselValue_slice_real_of_L2 {a R t : ℝ} {v : SpaceTime → Space}
    (i : Fin 3) (U : Bool × Fin 3 → L²c) (Z W : L²c) (Q : Fin 3 → L²c)
    (hU₁ : ∀ j, U (true,j) = Z) (hU₀ : ∀ j, U (false,j) = Q j) :
    let A (j : Fin 3) (x : Space) : ℂ := (jacobiBesselValueCoefficient a R v i (true,j) (t,x):ℝ)
    let g (x : Space) : ℂ := (jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℝ)
    ∀ (hA : ∀ j, MemLp (A j) ⊤ μ) (hg : MemLp g ⊤ μ),
    W = (∑ j, scalarCoefficientL2 (hA j) (besselGradientL2 j Z))+
      scalarCoefficientL2 hg (besselDivergenceL2 Q) →
    ∀ᵐ x ∂μ, (W x).re = ∑ j : Bool × Fin 3,
      jacobiBesselValueCoefficient a R v i j (t,x)*(besselGradientL2 j.2 (U j) x).re := by
  intro A g hA hg hW
  let C (j : Bool × Fin 3) (x : Space) : ℂ :=
    (jacobiBesselValueCoefficient a R v i j (t,x):ℝ)
  let X (j : Bool × Fin 3) := besselGradientL2 j.2 (U j)
  have hC (j : Bool × Fin 3) : MemLp (C j) ⊤ μ := by
    rcases j with ⟨s,j⟩
    cases s
    · exact hg
    · exact hA j
  let B (j : Bool × Fin 3) := scalarCoefficientL2 (hC j) (X j)
  have hSum : W = ∑ j, B j := by
    rw [hW,Fintype.sum_prod_type,Fintype.sum_bool]
    have h₀ (j : Fin 3) : B (false,j) = scalarCoefficientL2 hg (besselGradientL2 j (Q j)) := by
      change scalarCoefficientL2 (a := g) (hC (false,j)) (besselGradientL2 j (U (false,j))) = _
      rw [hU₀ j]
    have h₁ (j : Fin 3) : B (true,j) = scalarCoefficientL2 (hA j) (besselGradientL2 j Z) := by
      simp only [B,X,hU₁]
    have hWeight : scalarCoefficientL2 hg (besselDivergenceL2 Q) =
        ∑ j, scalarCoefficientL2 hg (besselGradientL2 j (Q j)) := by
      let V (j : Fin 3) := besselGradientL2 j (Q j)
      let H (j : Fin 3) := scalarCoefficientL2 hg (V j)
      change scalarCoefficientL2 hg (∑ j,V j) = ∑ j,H j
      apply Lp.ext
      filter_upwards [scalarCoefficientL2_ae hg (∑ j,V j),
        Lp.coeFn_fun_finsetSum Finset.univ V,Lp.coeFn_fun_finsetSum Finset.univ H,
        ae_all_iff.mpr (fun j => scalarCoefficientL2_ae hg (V j))] with x hWeight hV hH hProduct
      change (scalarCoefficientL2 hg (∑ j,V j)) x = (∑ j,H j) x
      rw [hWeight,hV,hH,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (hProduct j).symm)
    simp only [h₀,h₁,hWeight] <;> ac_rfl
  rw [hSum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ B,ae_all_iff.mpr
    (fun j => scalarCoefficientL2_ae (hC j) (X j))] with x hB hRep
  rw [show (∑ j,B j) x = ∑ j,B j x from hB,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [show B j x = _ from hRep j]; simp [C,X,Complex.mul_re]

set_option maxHeartbeats 16000000 in
theorem exists_finiteJacobiBesselValue_sameSourceTrace_slices :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T a R : ℝ} (hT : 0 < T), 1 ≤ R →
    ∀ {v : SpaceTime → Space} {ρ : SpaceTime → ℝ},
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    ∀ {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (V : List Space → Trace T (HilbertSpatialL2 Space)),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => V l t)) →
    (∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x)) →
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
    ∀ {A₀ A₁ U₀ U₁ B : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ → 0 ≤ B →
    let I := Icc (0:ℝ) T
    let c (i : Fin 3) (j : Bool × Fin 3) (t : I) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x)
    (∀ i j t (l : List (Fin 3)), l.length ≤ b →
      lpNorm (orderedDerivative (l.map axis) (c i (true,j) t)) 2 μ ≤ A₀) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ n+1 →
      lpNorm (orderedDerivative (l.map axis) (c i (true,j) t)) 2 μ ≤ A₁) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ n+1 →
      ∀ x, ‖orderedDerivative (l.map axis) (c i (false,j) t) x‖ ≤ B) →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ U₀) →
    (∀ j t k, k ≤ n → spatialWordMaximum (fun l => U j l t) k ≤ U₁) →
    ∃ Y : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => Y l t)) ∧
      Y [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, traceExtension hT.le (Y []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize Y (n+1)‖ ≤
        (2:ℝ)^(2*(n+1))*K*(A₁*U₀+(A₀+B)*U₁) := by
  obtain ⟨K,hK,hTame⟩ := exists_finiteJacobiBesselValue_trace_word_bound
  let C := ∑ i : Fin 3, ‖spatialAxisInsert i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨3*(C+1)*K,by positivity,?_⟩
  intro T a R hT hR v ρ hv b n hb hbn V hV hV₀ U hU hInit W Z Q G hRep hZ hQ A g hA hg hW
    A₀ A₁ U₀ U₁ B hA₀ hA₁ hU₀ hU₁ hB I c hAL hAH hBword hUL hUH
  have hCoord (i : Fin 3) := exists_finiteJacobiBesselValue_traceJets_of_velocity_slices
    (a := a) hT hR hv i n (by omega) V hV hV₀ U hU hInit
  choose J hJ hJrep hJ₀ A' X W' hAW hAR hX hXN hWR hSum using hCoord
  have hCdiff (i : Fin 3) (j : Bool × Fin 3) (t : I) : ContDiff ℝ ∞ (c i j t) :=
    jacobiBesselValueCoefficient_contDiff_slice (hv t) a (zero_lt_one.trans_le hR) i j
  have hPhysical (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ,
      traceExtension hT.le (J i []) t x = G (t,x) i := by
    filter_upwards [hRep i,hW i,ae_all_iff.mpr hZ,ae_all_iff.mpr hQ,ae_timeInterior T]
      with t hRep hWt hZt hQt ht
    let s := projIcc 0 T hT.le t
    have hs : (s : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hCalc := jacobiBesselValue_slice_real_of_L2 (a := a) (R := R) (v := v) i
      (fun j => U j [] s) (Z t) (W i t) (fun j => Q j t) hZt hQt (hA t i) (hg t i) hWt
    filter_upwards [hJrep i s,hCalc,hRep] with x h₁ h₂ h₃
    change J i [] s x = _
    rw [h₁,hs,← h₂,h₃]
  have hAwords (i j : Fin 3) (t : I) (k : ℕ) (hk : k ≤ n+1) :
      spatialWordMaximum (fun l => A' i j l t) k ≤
        if k ≤ b then A₀ else A₁ := by
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro d _
    let l := List.ofFn d
    have he : l.length = k := List.length_ofFn
    have hRep := hAR i j t (l.map axis) (by simpa only [List.length_map,he] using hk)
    have hMem := (memLp_congr_ae hRep).mp (Lp.memLp (A' i j (l.map axis) t))
    change ‖A' i j (l.map axis) t‖ ≤ _
    rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm hMem.1]
    split_ifs with hkb
    · exact hAL i j t l (he.trans_le hkb)
    · exact hAH i j t l (he.trans_le hk)
  have hAhi (i j : Fin 3) (t : I) (k : ℕ) (hk : k ≤ n+1) :
      spatialWordMaximum (fun l => A' i j l t) k ≤ A₁ := by
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro d _
    let l := List.ofFn d
    have he : l.length ≤ n+1 := List.length_ofFn.trans_le hk
    have hRep := hAR i j t (l.map axis) (by simpa only [List.length_map] using he)
    have hMem := (memLp_congr_ae hRep).mp (Lp.memLp (A' i j (l.map axis) t))
    change ‖A' i j (l.map axis) t‖ ≤ A₁
    rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm hMem.1]
    exact hAH i j t l he
  let M := (2:ℝ)^(n+1)*K*(A₁*(3*U₀)+(A₀+B)*(3*U₁))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hWord (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n+1) : ‖J i (l.map axis)‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro t
    rw [hSum i]
    have hCL (j : Fin 3) (s : I) (k : ℕ) (hk : k ≤ b) :
        spatialWordMaximum (fun w => A' i j w s) k ≤ A₀ := by
      simpa only [if_pos hk] using hAwords i j s k (by omega)
    have hXL (j : Bool × Fin 3) (s : I) (k : ℕ) (hk : k ≤ b) :
        spatialWordMaximum (fun w => X i j w s) k ≤ 3*U₀ :=
      (hXN i j s k (by omega)).trans (mul_le_mul (besselGradient_coordinate_bound_le_three _)
        (hUL j s _ ((min_le_left _ _).trans hk)) (spatialWordMaximum_nonneg _ _) (by norm_num))
    have hXH (j : Bool × Fin 3) (s : I) (k : ℕ) (hk : k ≤ n+1) :
        spatialWordMaximum (fun w => X i j w s) k ≤ 3*U₁ :=
      (hXN i j s k hk).trans (mul_le_mul (besselGradient_coordinate_bound_le_three _)
        (hUH j s _ (min_le_right _ _)) (spatialWordMaximum_nonneg _ _) (by norm_num))
    exact (hTame hb hbn (c i) (hCdiff i) (A' i) (X i) (W' i) (hAW i) (hAR i) (hX i) (hWR i)
      hA₀ hA₁ (by positivity) (by positivity) hB hCL (hAhi i) hXL hXH (hBword i) l hl t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hl) hK.le) (by positivity))
  obtain ⟨Y,hY,hY₀,hYR,hNorm⟩ := exists_jacobiPhysicalValue_sobolevTraceBound hT (n+1) G J hJ hJ₀ hPhysical
    (B := fun _ => M) (fun _ => hM) hWord
  refine ⟨Y,hY,hY₀,hYR,hNorm.trans ?_⟩
  rw [← Finset.sum_mul,show ∑ i : Fin 3, ‖spatialAxisInsert i‖ = C from rfl]
  calc
    _ ≤ (2:ℝ)^(n+1)*((C+1)*M) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hM) (by positivity)
    _ = _ := by dsimp only [M]; rw [Nat.mul_comm 2, pow_mul]; ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
theorem exists_finiteJacobiBesselValue_sameSourceTrace :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T a R : ℝ} (hT : 0 < T), 1 ≤ R →
    ∀ {v : SpaceTime → Space} {ρ : SpaceTime → ℝ},
    ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)) →
    ∀ {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (V : List Space → Trace T (HilbertSpatialL2 Space)),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => V l t)) →
    (∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x)) →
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
    ∀ {A₀ A₁ U₀ U₁ B : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ → 0 ≤ B →
    let I := Icc (0:ℝ) T
    let c (i : Fin 3) (j : Bool × Fin 3) (t : I) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x)
    (∀ i j t (l : List (Fin 3)), l.length ≤ b →
      lpNorm (orderedDerivative (l.map axis) (c i (true,j) t)) 2 μ ≤ A₀) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ n+1 →
      lpNorm (orderedDerivative (l.map axis) (c i (true,j) t)) 2 μ ≤ A₁) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ n+1 →
      ∀ x, ‖orderedDerivative (l.map axis) (c i (false,j) t) x‖ ≤ B) →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ U₀) →
    (∀ j t k, k ≤ n → spatialWordMaximum (fun l => U j l t) k ≤ U₁) →
    ∃ Y : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => Y l t)) ∧
      Y [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, traceExtension hT.le (Y []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize Y (n+1)‖ ≤
        (2:ℝ)^(2*(n+1))*K*(A₁*U₀+(A₀+B)*U₁) := by
  obtain ⟨K,hK,h⟩ := exists_finiteJacobiBesselValue_sameSourceTrace_slices
  refine ⟨K,hK,?_⟩
  intro T a R hT hR v ρ hv b n hb hbn
  have hVs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact h (a := a) (ρ := ρ) hT hR hVs (b := b) (n := n) hb hbn

end ChaplyginBlowup.Acoustic
