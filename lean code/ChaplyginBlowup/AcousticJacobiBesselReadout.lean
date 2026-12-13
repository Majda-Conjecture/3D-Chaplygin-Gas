import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.AcousticJacobiGraphReadout
import ChaplyginBlowup.AcousticBesselConservativeSlices

/-! The time graph for the actual weighted coefficient has the value
and derivative in the physical two-source identity. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution ContinuousLinearMap
open scoped ContDiff ENNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 8550000 in
theorem weightedPressureOperator_jacobi_component (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (y : SpaceTime) (p : ℝ) (q : Space) (i : Fin 3) :
    weightedPressureOperator a R c v y (p,q) i =
      -(∑ j : Fin 3, jacobiBesselValueCoefficient a R v i (true,j) y*q j)-
        jacobiBesselValueCoefficient a R v i (false,0) y*(c y^3*p) := by
  let g := conjugatingLogGradient a R y.2
  let K := velocitySkew v y-⟪v y,g⟫ • ContinuousLinearMap.id ℝ Space
  have hK (j : Fin 3) : K (axis j) i = jacobiBesselValueCoefficient a R v i (true,j) y := by
    simp only [K,g,jacobiBesselValueCoefficient,if_true,sub_apply,smul_apply,id_apply,PiLp.sub_apply,
      PiLp.smul_apply,smul_eq_mul]
  have hQ : (∑ j : Fin 3, q j • axis j) = q := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr q
  have hEval : K q i = ∑ j : Fin 3, jacobiBesselValueCoefficient a R v i (true,j) y*q j := by
    let P : Space →L[ℝ] ℝ := (EuclideanSpace.proj i).comp K
    change P q = _
    calc
      P q = P (∑ j : Fin 3, q j • axis j) := congrArg P hQ.symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul]
        change q j*(K (axis j) i) = _
        rw [hK,mul_comm]
  have ho : weightedPressureOperator a R c v y (p,q) = -(K q)-(c y^3*p) • g := by
    simp only [weightedPressureOperator,K,g,sub_apply,smul_apply,comp_apply,coe_snd',coe_fst',
      smulRight_apply,smul_smul,id_apply]
    abel
  rw [ho,PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,hEval]
  change -(∑ j : Fin 3, jacobiBesselValueCoefficient a R v i (true,j) y*q j)-(c y^3*p)*g i = _
  rw [mul_comm (c y^3*p)]
  rfl

set_option maxHeartbeats 23000000 in
theorem exists_jacobiBesselValueGraph_readout {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (i : Fin 3)
    (X Q : Fin 3 → H1 (E := L²c) T)
    (hX₀ : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ₀ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    (z dz : ℝ → Dist) (q dq : ℝ → Fin 3 → Dist)
    {B B₁ : ℝ} (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) :
    let τ := timeMeasure T
    let f := jacobiBesselValueCoefficient a R v i
    let A (j : Bool × Fin 3) (y : SpaceTime) := f j y • ContinuousLinearMap.id ℝ ℂ
    let C (t : ℝ) (j : Fin 3) (x : Space) := (f (true,j) (t,x) : ℂ)
    let g (t : ℝ) (x : Space) := (f (false,0) (t,x) : ℂ)
    let dC (t : ℝ) (j : Fin 3) (x : Space) := ((directional (1,0) (f (true,j)) (t,x) : ℝ) : ℂ)
    let dg (t : ℝ) (x : Space) := ((directional (1,0) (f (false,0)) (t,x) : ℝ) : ℂ)
    (∀ j y, y ∈ Icc 0 T ×ˢ (univ : Set Space) → ‖A j y‖ ≤ B) →
    (∀ j y, y ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A j) y‖ ≤ B₁) →
    (∀ᵐ t ∂τ, ∀ j, boundedSobolevCoefficient 0 (C t j) ∧ boundedSobolevCoefficient 0 (dC t j)) →
    (∀ᵐ t ∂τ, boundedSobolevCoefficient 0 (g t) ∧ boundedSobolevCoefficient 0 (dg t)) →
    (∀ j, ∀ᵐ t ∂τ,
      D ((X j : Graph T L²c).fst t) = ∂_{axis j} (physicalBesselDist (z t)) ∧
      D ((X j : Graph T L²c).snd t) = ∂_{axis j} (physicalBesselDist (dz t)) ∧
      D ((Q j : Graph T L²c).fst t) = ∂_{axis j} (physicalBesselDist (q t j)) ∧
      D ((Q j : Graph T L²c).snd t) = ∂_{axis j} (physicalBesselDist (dq t j))) →
    ∃ W : H1 (E := L²c) T,
      trace hT W (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂τ,
        D ((W : Graph T L²c).fst t) =
          (∑ j, smulLeftCLM ℂ (C t j) (∂_{axis j} (physicalBesselDist (z t))))+
            smulLeftCLM ℂ (g t) (physicalBesselDist (∑ j, ∂_{axis j} (q t j))) ∧
        D ((W : Graph T L²c).snd t) =
          (∑ j, (smulLeftCLM ℂ (dC t j) (∂_{axis j} (physicalBesselDist (z t)))+
            smulLeftCLM ℂ (C t j) (∂_{axis j} (physicalBesselDist (dz t)))))+
          (smulLeftCLM ℂ (dg t) (physicalBesselDist (∑ j, ∂_{axis j} (q t j)))+
            smulLeftCLM ℂ (g t) (physicalBesselDist (∑ j, ∂_{axis j} (dq t j)))) := by
  intro τ f A C g dC dg hA hA₁ hC hG hGraphs
  have hGraph := exists_jacobiBesselValue_graph hT hR hv i X Q hX₀ hQ₀ hB hB₁ hA hA₁
  rcases hGraph with ⟨W,hW,hDW,hW₀⟩
  refine ⟨W,hW₀,?_⟩
  have hT' : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := ae_timeInterior T
  filter_upwards [hT',hW,hDW,hC,hG,ae_all_iff.mpr hGraphs] with t ht hVal hDer hBound hBnd hP
  have hAVal (j : Bool × Fin 3) (x : Space) (u : ℂ) :
      A j (t,x) u = (if j.1 then C t j.2 x else g t x)*u := by
    rcases j with ⟨b,j⟩
    cases b <;> simp [A,C,g,Complex.real_smul,f,jacobiBesselValueCoefficient]
  have hADer (j : Bool × Fin 3) (x : Space) (u : ℂ) :
      directional (1,0) (A j) (t,x) u =
        (if j.1 then dC t j.2 x else dg t x)*u := by
    have hSmooth : ContDiffOn ℝ ∞ (f j) (Ioo 0 T ×ˢ (univ : Set Space)) :=
      (jacobiBesselValueCoefficient_contDiffOn_cylinder
      (uniqueDiffOn_Icc hT) hv a hR i j).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hO : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
    have hx : (t,x) ∈ Ioo 0 T ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
    have hD := (hSmooth.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have he : directional (1,0) (A j) (t,x) =
        directional (1,0) (f j) (t,x) • ContinuousLinearMap.id ℝ ℂ := by
      change fderiv ℝ (fun y => f j y • ContinuousLinearMap.id ℝ ℂ) (t,x) (1,0) = _
      have hAD := hD.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)
      exact congrArg (fun L : SpaceTime →L[ℝ] (ℂ →L[ℝ] ℂ) => L (1,0)) hAD.fderiv
    rw [he,smul_apply,id_apply,Complex.real_smul]
    rcases j with ⟨b,j⟩
    cases b
    · have hg' : f (false,j) = f (false,0) := rfl
      simp only [hg',dg,Bool.false_eq_true,ite_false]
    · rfl
  have hValue := hVal.mono fun x hx => by
    simpa only [hAVal] using hx
  refine weightedJacobiValueSource_read_graph (C t) (dC t) (g t) (dg t)
    (fun j => (hBound j).1) (fun j => (hBound j).2) hBnd.1 hBnd.2
    (fun j => (X j : Graph T L²c).fst t) (fun j => (Q j : Graph T L²c).fst t)
    (fun j => (X j : Graph T L²c).snd t) (fun j => (Q j : Graph T L²c).snd t)
    (z t) (dz t) (q t) (dq t) (fun j => (hP j).1) (fun j => (hP j).2.1)
    (fun j => (hP j).2.2.1) (fun j => (hP j).2.2.2)
    ((W : Graph T L²c).fst t) ((W : Graph T L²c).snd t) hValue ?_
  let U (j : Bool × Fin 3) := if j.1 then X j.2 else Q j.2
  filter_upwards [hDer] with x hx
  change (W : Graph T L²c).snd t x = ∑ j : Bool × Fin 3,
    (directional (1,0) (A j) (t,x) ((U j : Graph T L²c).fst t x)+
      A j (t,x) ((U j : Graph T L²c).snd t x)) at hx
  rw [hx]
  apply Finset.sum_congr rfl
  intro j _
  rw [hAVal,hADer]
  rcases j with ⟨b,j⟩
  cases b <;> rfl

set_option maxHeartbeats 13000000 in
/-- Read the actual weighted momentum source in each spatial slice.
The same cubic pressure and gradient that enter the Bessel graphs occur
in the physical force. -/
theorem weightedJacobiForce_toDist_of_physicalSlices {T : ℝ} (a R : ℝ)
    (c p : SpaceTime → ℝ) (v q G F : SpaceTime → Space)
    (Gₜ Fₜ : Fin 3 → TimeL2 T L²c) (P : TimeL2 T Helmholtz.ScalarL2)
    (Q : Fin 3 → TimeL2 T Helmholtz.ScalarL2)
    (hG : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => (G (t,x) i : ℂ)) =ᵐ[volume] Gₜ i t)
    (hF : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => (F (t,x) i : ℂ)) =ᵐ[volume] Fₜ i t)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => c (t,x)^3*p (t,x)) =ᵐ[volume] P t)
    (hQ : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => q (t,x) i) =ᵐ[volume] Q i t)
    (hEq : G =ᵐ[slabVolume T] fun z => F z+weightedPressureOperator a R c v z (p z,q z)) :
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    (∀ᵐ t ∂timeMeasure T, ∀ i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, boundedSobolevCoefficient 0 (g t i)) →
    ∀ i, ∀ᵐ t ∂timeMeasure T,
      D (Gₜ i t) = D (Fₜ i t)-
        (∑ j, smulLeftCLM ℂ (C t i j) (D (complexifySpatialL2 (Q j t))))-
        smulLeftCLM ℂ (g t i) (D (complexifySpatialL2 (P t))) := by
  intro C g hC hg i
  have hEq' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      G (t,x) = F (t,x)+weightedPressureOperator a R c v (t,x) (p (t,x),q (t,x)) := by
    rw [slabVolume_eq_prod] at hEq
    exact Measure.ae_ae_eq_curry_of_prod hEq
  filter_upwards [hG i,hF i,hP,ae_all_iff.mpr hQ,hEq',hC,hg] with t hGt hFt hPt hQt hEt hCt hgt
  refine weightedJacobiForce_toDist_of_slice (C t i) (g t i) (hCt i) (hgt i)
    (Gₜ i t) (Fₜ i t) (complexifySpatialL2 (P t)) (fun j => complexifySpatialL2 (Q j t)) ?_
  have hZq := ae_all_iff.mpr fun j : Fin 3 => complexifySpatialL2_of_rep (hQt j)
  filter_upwards [hGt,hFt,complexifySpatialL2_of_rep hPt,hZq,hEt] with x hGx hFx hPx hQx hEx
  rw [← hGx,← hFx,hPx,hEx,PiLp.add_apply,weightedPressureOperator_jacobi_component]
  simp only [C,g,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_sum,
    Complex.ofReal_mul,hQx]
  abel

end ChaplyginBlowup.Acoustic
