import ChaplyginBlowup.AcousticJacobiPhysicalSourceRegularity
import ChaplyginBlowup.AcousticJacobiBesselTraceJets
import ChaplyginBlowup.AcousticBesselDivergenceTime
import ChaplyginBlowup.AcousticBesselRemainderL2
import ChaplyginBlowup.SlabOrderedSpatialCoefficients
import ChaplyginBlowup.PiolaSourceCoefficientJets
import ChaplyginBlowup.LagrangianCoefficientSmoothness

/-! The continuous Sobolev trace of the regularized source represents
the same field as the distributional splitting of the weighted force.
The regular source uses the same mass normalisation as the weak
Jacobi equation and requires only square integrability in time. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal LineDeriv Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 8500000 in
theorem jacobiBesselValue_slice_real_of_distribution
    {a R t : ℝ} {v : SpaceTime → Space} (i : Fin 3)
    (U : Bool × Fin 3 → L²c) (Z W : L²c) (Q : Fin 3 → L²c)
    (hU₁ : ∀ j, U (true,j) = Z) (hU₀ : ∀ j, U (false,j) = Q j) :
    let C (j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    (∀ j, boundedSobolevCoefficient 0 (C j)) → boundedSobolevCoefficient 0 g →
    D W = (∑ j, smulLeftCLM ℂ (C j) (∂_{axis j} (physicalBesselDist (D Z))))+
      smulLeftCLM ℂ g (physicalBesselDist (∑ j, ∂_{axis j} (D (Q j)))) →
    ∀ᵐ x ∂(volume : Measure Space), (W x).re =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x)*
        (besselGradientL2 j.2 (U j) x).re := by
  intro C g hC hg hW
  let b (j : Bool × Fin 3) := if j.1 then C j.2 else g
  have hb (j : Bool × Fin 3) : boundedSobolevCoefficient 0 (b j) := by
    rcases j with ⟨flag,j⟩
    cases flag
    · exact hg
    · exact hC j
  let X (j : Bool × Fin 3) := besselGradientL2 j.2 (U j)
  let A (j : Bool × Fin 3) := scalarCoefficientL2 ((hb j [] (by decide)).2) (X j)
  have hA (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space), A j x = b j x*X j x :=
    scalarCoefficientL2_ae ((hb j [] (by decide)).2) (X j)
  have hSum : ∀ᵐ x ∂(volume : Measure Space), (∑ j, A j) x = ∑ j, b j x*X j x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ A,ae_all_iff.mpr hA] with x hx hAx
    rw [show (∑ j, A j) x = ∑ j, A j x from hx]
    exact Finset.sum_congr rfl fun j _ => hAx j
  have hDist := finiteCoefficientL2_toDist_of_ae b X (∑ j, A j)
    (fun j => (hb j [] (by decide)).1) (fun j => (hb j [] (by decide)).2) hSum
  have hDiv : (∑ j : Fin 3, D (besselGradientL2 j (Q j))) =
      physicalBesselDist (∑ j : Fin 3, ∂_{axis j} (D (Q j))) := by
    exact ((map_sum D (fun j => besselGradientL2 j (Q j)) Finset.univ).symm).trans
      (besselDivergenceL2_as_distribution Q)
  have hDivMul : (∑ j : Fin 3, smulLeftCLM ℂ g (D (besselGradientL2 j (Q j)))) =
      smulLeftCLM ℂ g (physicalBesselDist (∑ j : Fin 3, ∂_{axis j} (D (Q j)))) := by
    rw [← map_sum,hDiv]
  have hGrad (j : Fin 3) : D (besselGradientL2 j Z) = ∂_{axis j} (physicalBesselDist (D Z)) :=
    (physicalBesselGradientDist_of_L2 j Z).symm
  have hD : D W = D (∑ j, A j) := by
    rw [hDist,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [b,X,Bool.false_eq_true,ite_false,ite_true,hU₀,hU₁,hGrad,hDivMul]
    rw [hW] <;> abel
  have hInj : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Space)) (p := 2))
  have hEq := hInj hD
  filter_upwards [hSum] with x hx
  change Complex.reCLM (W x) = _
  rw [hEq,hx,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases j with ⟨flag,j⟩
  cases flag <;> simp [b,C,g,X,jacobiBesselValueCoefficient,Complex.mul_re]

set_option maxHeartbeats 8500000 in
/-- A continuous representative given by the Bessel formula represents
the value source in the original weak Jacobi equation. -/
theorem jacobiValueTrace_rep_of_distribution {T a R : ℝ} (hT : 0 < T)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ} (i : Fin 3)
    (U : Bool × Fin 3 → Trace T L²c) (V : Trace T Helmholtz.ScalarL2)
    (W Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c) (G : MassSlabL2 T ρ)
    (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (W t x).re = G (t,x) i)
    (hZ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j)) t = Z t)
    (hQ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j)) t = Q j t)
    (hValue : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), V t x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j t)) x).re) :
    let C (t : ℝ) (j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j, boundedSobolevCoefficient 0 (C t j)) →
    (∀ t ∈ Icc (0:ℝ) T, boundedSobolevCoefficient 0 (g t)) →
    (∀ᵐ t ∂timeMeasure T, D (W t) =
      (∑ j, smulLeftCLM ℂ (C t j) (∂_{axis j} (physicalBesselDist (D (Z t)))))+
        smulLeftCLM ℂ (g t) (physicalBesselDist (∑ j, ∂_{axis j} (D (Q j t))))) →
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le V t x = G (t,x) i := by
  intro C g hC hg hW
  filter_upwards [hRep,hW,ae_all_iff.mpr hZ,ae_all_iff.mpr hQ,ae_timeInterior T]
    with t hR' hD hZt hQt ht
  let s := projIcc 0 T hT.le t
  have ht' : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have hs : (s : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le ht')
  have hCalc := jacobiBesselValue_slice_real_of_distribution (a := a) (R := R) (v := v) i
    (fun j => U j s) (Z t) (W t) (fun j => Q j t) hZt hQt (hC t ht') (hg t ht') hD
  filter_upwards [hValue s,hCalc,hR'] with x h₁ h₂ h₃
  change V s x = _
  rw [h₁,hs,← h₂,h₃]

set_option maxHeartbeats 13000000 in
theorem exists_jacobiPhysicalValue_coordinateTraceJets_of_distribution {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (m : ℕ)
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0)
    (W : Fin 3 → TimeL2 T L²c) (Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c)
    (G : MassSlabL2 T ρ)
    (hRep : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (W i t x).re = G (t,x) i)
    (hZ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j) []) t = Z t)
    (hQ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j) []) t = Q j t) :
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    (∀ t i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ t i, boundedSobolevCoefficient 0 (g t i)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, D (W i t) =
      (∑ j, smulLeftCLM ℂ (C t i j) (∂_{axis j} (physicalBesselDist (D (Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (Q j t))))) →
    ∀ (b : Fin 3 → Bool × Fin 3 → List Space → ℝ) (L : Fin 3 → Bool × Fin 3 → List Space → ℝ≥0),
    (∀ i j t l x, ‖orderedDerivative l (A i j t) x‖ ≤ b i j l) →
    (∀ i j l t s x, ‖orderedDerivative l (A i j t) x-orderedDerivative l (A i j s) x‖ ≤
      L i j l*dist t s) →
    ∃ V : Fin 3 → List Space → Trace T Helmholtz.ScalarL2,
      (∀ i t, HasSpatialWeakDerivativesTo (m+1) (fun l => V i l t)) ∧
      (∀ i, V i [] (leftEndpoint hT.le) = 0) ∧
      (∀ i (t : Icc (0:ℝ) T), ∀ᵐ x ∂(volume : Measure Space), V i [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (V i []) t x = G (t,x) i := by
  intro C g A hC hg hW b L hb hL
  have hTrace (i : Fin 3) := exists_jacobiBesselValue_traceJets hT hR hv i m U hU h₀
    (b i) (L i) (hb i) (hL i)
  choose V hV hBase hZero _ using hTrace
  exact ⟨V,hV,hZero,hBase,fun i => jacobiValueTrace_rep_of_distribution hT i (fun j => U j [])
    (V i []) (W i) Z Q G (hRep i) hZ hQ (hBase i) (fun t _ => hC t i) (fun t _ => hg t i) (hW i)⟩

set_option maxHeartbeats 13000000 in
theorem exists_jacobiPhysicalValue_traceJets_of_distribution {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (m : ℕ)
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0)
    (W : Fin 3 → TimeL2 T L²c) (Z : TimeL2 T L²c) (Q : Fin 3 → TimeL2 T L²c)
    (G : MassSlabL2 T ρ)
    (hRep : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (W i t x).re = G (t,x) i)
    (hZ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (true,j) []) t = Z t)
    (hQ : ∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U (false,j) []) t = Q j t) :
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    (∀ t i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ t i, boundedSobolevCoefficient 0 (g t i)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, D (W i t) =
      (∑ j, smulLeftCLM ℂ (C t i j) (∂_{axis j} (physicalBesselDist (D (Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (Q j t))))) →
    ∀ (b : Fin 3 → Bool × Fin 3 → List Space → ℝ) (L : Fin 3 → Bool × Fin 3 → List Space → ℝ≥0),
    (∀ i j t l x, ‖orderedDerivative l (A i j t) x‖ ≤ b i j l) →
    (∀ i j l t s x, ‖orderedDerivative l (A i j t) x-orderedDerivative l (A i j s) x‖ ≤
      L i j l*dist t s) →
    ∃ V : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (V []) t x = G (t,x) := by
  intro C g A hC hg hW b L hb hL
  obtain ⟨V,hV,hZero,_,hRep'⟩ :=
    exists_jacobiPhysicalValue_coordinateTraceJets_of_distribution
      hT hR hv m U hU h₀ W Z Q G hRep hZ hQ hC hg hW b L hb hL
  exact exists_jacobiPhysicalValue_traceJets hT (m+1) G V hV hZero hRep'

set_option maxHeartbeats 10000000 in
theorem exists_normalisedJacobiSource_spatialJets {T : ℝ}
    (n : ℕ) {O V : Set SpaceTime} (hO : IsOpen O) (hS : (slabInterior T : Set SpaceTime) ⊆ O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (p g : TimeL2 T TimeSobolev.SpatialL2) (P : List Space → spaceFirstL2 T)
    (hP : HasSpatialWeakDerivativesTo n P) (hP₀ : P [] = slabSpatialSlices T p)
    (hg : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      g t x = Real.sqrt (lagrangianMass X ρ (t,x)) • p t x) :
    let M (z : SpaceTime) := Real.sqrt (lagrangianMass X ρ z) • ContinuousLinearMap.id ℝ Space
    let d (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) M
    (∀ l : List Space, l.length ≤ n → ∃ K : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime), ‖d l z‖ ≤ K) →
    (∀ l : List Space, l.length < n → ∃ K : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖(fderiv ℝ (d l) z).comp (inr ℝ ℝ Space)‖ ≤ K) →
    ∃ G : List Space → spaceFirstL2 T,
      G [] = slabSpatialSlices T g ∧ HasSpatialWeakDerivativesTo n G := by
  intro M d hBound hLip
  have hM : ContDiffOn ℝ ∞ M O :=
    ((lagrangianMass_contDiffOn hO hX hρ hMap).sqrt (fun z hz => (hw z hz).ne')).smul contDiffOn_const
  have hJets := exists_orderedSpatialSlabCoefficients n hO hS hM hBound hLip
  rcases hJets with ⟨C,hC,hCmeas,hMem,hCder⟩
  have hOps := exists_slabCoefficientDerivativeMultipliers n C hMem (fun l _ => hCmeas l) hCder
  rcases hOps with ⟨A,hA,hAder⟩
  let G (l : List Space) := A [] (P l)+spatialWeakCommutator A P l
  refine ⟨G,?_,hP.operatorProduct A hAder⟩
  let e := slabL2Slices T
  let f := e.symm p
  let hC₀ := hMem [] (Nat.zero_le n)
  let u := boundedL2Multiplier hC₀ f
  have hEf : slabSpatialSlices T p = spaceFirstSlabEquiv T f := by
    change slabSpatialSlices T p = slabSpatialSlices T (e (e.symm p))
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [G,spatialWeakCommutator_nil,add_zero,hP₀,hA [] (Nat.zero_le n),hEf,spaceFirstSlabMultiplier_apply]
  change slabSpatialSlices T (e u) = slabSpatialSlices T g
  congr 1
  have hPt : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), p t x = f (t,x) := by
    have hp : slabL2Slices T f = p := e.apply_symm_apply p
    have ha := slabL2Slices_ae f
    rw [hp] at ha
    exact ha
  apply Lp.ext
  filter_upwards [slabL2Slices_ae u,Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae hC₀ f),
    hPt,hg,ae_timeInterior T] with t hU hMul hPt hGt ht
  apply Lp.ext
  filter_upwards [hU,hMul,hPt,hGt] with x hu ha hp hg
  change e u t x = g t x
  rw [hu,ha,← hp,hg,hC [] ⟨ht,mem_univ x⟩] <;> rfl

end ChaplyginBlowup.Acoustic
