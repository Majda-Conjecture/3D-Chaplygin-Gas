import ChaplyginBlowup.AcousticJacobiSameSourceTrace
import ChaplyginBlowup.AcousticJacobiValueTraceBudget
import ChaplyginBlowup.JacobiBesselTameTrace

/-! The one-derivative estimate applies to the continuous representative
of the same value source as the weak Jacobi equation. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal LineDeriv

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

/-- A continuous real-valued spatial trace and a time-L² representative
of the same physical field agree after complexification. -/
theorem traceExtension_eq_complexify_timeL2_of_rep {T : ℝ} (hT : 0 < T)
    (U : Trace T L²c) (Z : TimeL2 T Helmholtz.ScalarL2) (F : SpaceTime → ℝ)
    (hU : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), U t x = (F (t,x) : ℂ))
    (hZ : ∀ᵐ t ∂timeMeasure T, (fun x => F (t,x)) =ᵐ[volume] Z t) :
    ∀ᵐ t ∂timeMeasure T, traceExtension hT.le U t =
      (complexifySpatialL2.compLpL 2 (timeMeasure T) Z) t := by
  filter_upwards [hZ,complexifySpatialL2.coeFn_compLpL Z,ae_timeInterior T] with t hz hm ht
  let s := projIcc 0 T hT.le t
  have hs : (s : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
  change U s = (complexifySpatialL2.compLpL 2 (timeMeasure T) Z) t
  rw [hm]
  apply Lp.ext
  filter_upwards [hU s,hz,Complex.ofRealCLM.coeFn_compLpL (Z t)] with x hu hz' hm'
  change complexifySpatialL2 (Z t) x = Complex.ofRealCLM (Z t x) at hm'
  rw [hu,hs,hm',Complex.ofRealCLM_apply,hz']

set_option maxHeartbeats 14000000 in
theorem exists_jacobiPhysicalValue_tameSobolevTrace_of_distribution {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ ℂ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
      {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
      (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
      {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (U : Bool × Fin 3 → List Space → Trace T L²c),
    (∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t)) →
    (∀ j, U j [] (leftEndpoint hT.le) = 0) →
    ∀ (W : Fin 3 → TimeL2 T L²c) (Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c)
      (G : MassSlabL2 T ρ),
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (W i t x).re = G (t,x) i) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j) []) t = Z t) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j) []) t = Q j t) →
    let c (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    let A₀ (i : Fin 3) (j : Bool × Fin 3) (x : Space) :=
      (if j.1 then 0 else conjugatingLogGradient a R x i) • ContinuousLinearMap.id ℝ ℂ
    let q (i : Fin 3) (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries B (A i j t x-A₀ i j x))
    (∀ t i j, boundedSobolevCoefficient 0 (c t i j)) →
    (∀ t i, boundedSobolevCoefficient 0 (g t i)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, D (W i t) =
      (∑ j, smulLeftCLM ℂ (c t i j) (∂_{axis j} (physicalBesselDist (D (Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (Q j t))))) →
    ∀ (s s₀ : Fin 3 → Bool × Fin 3 → List Space → ℝ) (L : Fin 3 → Bool × Fin 3 → List Space → ℝ≥0),
    (∀ i j t l x, ‖orderedDerivative l (A i j t) x‖ ≤ s i j l) →
    (∀ i j l x, ‖orderedDerivative l (A₀ i j) x‖ ≤ s₀ i j l) →
    (∀ i j l t u x, ‖orderedDerivative l (A i j t) x-orderedDerivative l (A i j u) x‖ ≤ L i j l*dist t u) →
    ∀ {S E ALo AHi ULo UHi : ℝ}, 0 ≤ S → 0 ≤ E → 0 < ALo → 0 ≤ AHi → 0 ≤ ULo → 0 ≤ UHi →
    (∀ i j (l : List (Fin 3)), l.length ≤ b → s i j (l.map axis) ≤ S) →
    (∀ i j (l : List (Fin 3)), l ≠ [] → l.length ≤ m+1 → s₀ i j (l.map axis) ≤ E) →
    (∀ i j t (l : List Space), l.length ≤ m+1 → MemLp (q i j t l) 2 (volume : Measure Space)) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ b → lpNorm (q i j t (l.map axis)) 2 volume ≤ ALo) →
    (∀ i j t (l : List (Fin 3)), l.length ≤ m+1 → lpNorm (q i j t (l.map axis)) 2 volume ≤ AHi) →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ ULo) →
    (∀ j t k, k ≤ m → spatialWordMaximum (fun l => U j l t) k ≤ UHi) →
    ∃ V : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (V []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize V (m+1)‖ ≤
        K*(2:ℝ)^(m+1)*(S*UHi+(2:ℝ)^(m+1)*(C*(AHi*ULo+ALo*UHi)+(S+E)*UHi)) := by
  obtain ⟨C,K,hC,hK,hTame⟩ := exists_jacobiBesselValue_tameTrace_from_predecessor B
  let A := ∑ i : Fin 3, ‖spatialAxisInsert i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨C,(A+1)*K,hC,by positivity,?_⟩
  intro T a R hT hR v ρ hv b m hb hbm U hU hInitial W Z Q G hRep hZ hQ c g M M₀ q
    hc hg hW s s₀ L hs hs₀ hL S E ALo AHi ULo UHi hS hE hALo hAHi hULo hUHi
    hSLow hEHigh hLp hLo hHi hUL hUH
  obtain ⟨J,hJ,hJ₀,hCalc,hJR⟩ :=
    exists_jacobiPhysicalValue_coordinateTraceJets_of_distribution
      hT hR hv m U hU hInitial W Z Q G hRep hZ hQ hc hg hW s L hs hL
  have hM (i : Fin 3) (j : Bool × Fin 3) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (M i j t) := by
    have h := jacobiBesselValueCoefficient_contDiffOn_cylinder (uniqueDiffOn_Icc hT) hv a hR i j
    have ht : ContDiff ℝ ∞ (fun x : Space => jacobiBesselValueCoefficient a R v i j (t,x)) :=
      contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    exact ht.smul contDiff_const
  have hM₀ (i : Fin 3) (j : Bool × Fin 3) : ContDiff ℝ ∞ (M₀ i j) := by
    rcases j with ⟨flag,k⟩
    cases flag
    · have h : ContDiff ℝ ∞ (fun x => conjugatingLogGradient a R x i) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (conjugatingLogGradient_contDiff a hR)
      exact h.smul contDiff_const
    · change ContDiff ℝ ∞ (fun _ : Space => (0 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      exact contDiff_const
  let F := S*UHi+(2:ℝ)^(m+1)*(C*(AHi*ULo+ALo*UHi)+(S+E)*UHi)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hWord (i : Fin 3) := (hTame hT.le i hb hbm U (J i) hU (hJ i) (hCalc i) hInitial
    (hM i) (hM₀ i) (s i) (s₀ i) (hs i) (hs₀ i)
    hS hE hALo hAHi hULo hUHi (hSLow i) (hEHigh i) (hLp i) (hLo i) (hHi i) hUL hUH).2
  obtain ⟨V,hV,hV₀,hVR,hNorm⟩ := exists_jacobiPhysicalValue_sobolevTraceBound hT (m+1)
    G J hJ hJ₀ hJR (B := fun _ => K*F) (fun _ => mul_nonneg hK.le hF) hWord
  refine ⟨V,hV,hV₀,hVR,hNorm.trans ?_⟩
  change (2:ℝ)^(m+1)*(∑ i : Fin 3, ‖spatialAxisInsert i‖*(K*F)) ≤ (A+1)*K*(2:ℝ)^(m+1)*F
  rw [← Finset.sum_mul]
  change (2:ℝ)^(m+1)*(A*(K*F)) ≤ (A+1)*K*(2:ℝ)^(m+1)*F
  calc
    _ ≤ (2:ℝ)^(m+1)*((A+1)*(K*F)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hK.le hF))
      (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
