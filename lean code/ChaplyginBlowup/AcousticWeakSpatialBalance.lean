import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.WeakGradient
import ChaplyginBlowup.AcousticPotentialLocal
import ChaplyginBlowup.SymmetricPhysicalTesting
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Spatial differentiation of the distributional acoustic balances.
The proof only uses compact tests on the open time slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace NNReal ENNReal Topology

namespace ChaplyginBlowup.Acoustic

/-- A weak spatial derivative represented by a locally integrable function. -/
structure IsSlabWeakSpatialDerivative (I : Set ℝ) (e : Space)
    (u u' : SpaceTime → ℝ) : Prop where
  value_local : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume
  derivative_local : LocallyIntegrableOn u' (Prod.fst ⁻¹' I) volume
  test_eq : ∀ φ : SpaceTime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Prod.fst ⁻¹' I →
      ∫ z, u' z*φ z = -(∫ z, u z*directional (0,e) φ z)

private theorem directional_support (d : SpaceTime) (φ : SpaceTime → ℝ) :
    tsupport (directional d φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ d

private theorem test_directional_smooth (d : SpaceTime) {φ : SpaceTime → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (directional d φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem integrable_against_test {I : Set ℝ} {u φ : SpaceTime → ℝ}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume) (hφ : Continuous φ)
    (hK : HasCompactSupport φ) (hS : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    Integrable (fun z => u z*φ z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
    ((hu.integrableOn_compact_subset hS hK).mul_continuousOn hφ.continuousOn hK)
  intro z hz
  exact subset_tsupport _ (Function.mem_support.mpr fun he =>
    Function.mem_support.mp hz (by simp [he]))

theorem IsSlabWeakSpatialDerivative.integrable_test {I : Set ℝ} {e : Space}
    {u u' φ : SpaceTime → ℝ} (hu : IsSlabWeakSpatialDerivative I e u u')
    (hφ : Continuous φ) (hK : HasCompactSupport φ) (hS : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    Integrable (fun z => u z*φ z) volume ∧ Integrable (fun z => u' z*φ z) volume :=
  ⟨integrable_against_test hu.value_local hφ hK hS,
    integrable_against_test hu.derivative_local hφ hK hS⟩

private theorem spaceTime_gradient_inner_eq_sum (A : SpaceTime → Space)
    {φ : SpaceTime → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : SpaceTime) :
    ⟪A z,spatialGradient φ z⟫ = ∑ i : Fin 3, A z i*directional (spatialDirection i) φ z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (star (WithLp.ofLp (A z))) i = A z i by simp]
  rw [mul_comm]
  exact congrArg (fun y : ℝ => A z i*y)
    (spatialGradient_coordinate (hφ.differentiable (by simp) z) i)

private theorem integral_balanceTest_eq {I : Set ℝ} {u b φ : SpaceTime → ℝ}
    {A : SpaceTime → Space}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hA : ∀ i : Fin 3, LocallyIntegrableOn (fun z => A z i) (Prod.fst ⁻¹' I) volume)
    (hb : LocallyIntegrableOn b (Prod.fst ⁻¹' I) volume)
    (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (hS : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    Integrable (balanceTest u A b φ) volume ∧
      ∫ z, balanceTest u A b φ z =
        (∫ z, u z*timePartial φ z) -
        (∑ i : Fin 3, ∫ z, A z i*directional (spatialDirection i) φ z) + (∫ z, b z*φ z) := by
  have hTime : Integrable (fun z => u z*timePartial φ z) volume := by
    change Integrable (fun z => u z*directional (1,0) φ z) volume
    exact integrable_against_test hu (test_directional_smooth _ hφ).continuous
      (hK.fderiv_apply ℝ _) ((directional_support _ _).trans hS)
  have hFlux (i : Fin 3) : Integrable (fun z => A z i*directional (spatialDirection i) φ z) volume :=
    integrable_against_test (hA i) (test_directional_smooth _ hφ).continuous
      (hK.fderiv_apply ℝ _) ((directional_support _ _).trans hS)
  have hSrc := integrable_against_test hb hφ.continuous hK hS
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hFlux i)
  have hEq : balanceTest u A b φ = fun z =>
      u z*timePartial φ z - (∑ i : Fin 3, A z i*directional (spatialDirection i) φ z) + b z*φ z :=
    funext fun z => by rw [balanceTest,spaceTime_gradient_inner_eq_sum A hφ]
  rw [hEq]
  refine ⟨(hTime.sub hSum).add hSrc,?_⟩
  change (∫ z, ((fun w => u w*timePartial φ w) -
    (fun w => ∑ i : Fin 3, A w i*directional (spatialDirection i) φ w)) z+b z*φ z) = _
  rw [integral_add (hTime.sub hSum) hSrc]
  simp only [Pi.sub_apply]
  rw [integral_sub hTime hSum,integral_finsetSum _ (fun i _ => hFlux i)]

/-- Differentiating a balance in space commutes with the time derivative and
the divergence without assuming a classical derivative of the solution. -/
theorem WeakBalanceOn.spatialDerivative {I : Set ℝ} {e : Space}
    {u u' b b' : SpaceTime → ℝ} {A A' : SpaceTime → Space}
    (h : WeakBalanceOn I u A b) (hu : IsSlabWeakSpatialDerivative I e u u')
    (hA : ∀ i : Fin 3, IsSlabWeakSpatialDerivative I e (fun z => A z i) (fun z => A' z i))
    (hb : IsSlabWeakSpatialDerivative I e b b') : WeakBalanceOn I u' A' b' := by
  intro φ hφ hK hS
  let d : SpaceTime := (0,e)
  let f := directional d φ
  have hf : ContDiff ℝ ∞ f := test_directional_smooth _ hφ
  have hfK : HasCompactSupport f := hK.fderiv_apply ℝ _
  have hfS : tsupport f ⊆ Prod.fst ⁻¹' I := (directional_support _ _).trans hS
  have hT := integral_balanceTest_eq hu.value_local (fun i => (hA i).value_local)
    hb.value_local hf hfK hfS
  have hT' := integral_balanceTest_eq hu.derivative_local (fun i => (hA i).derivative_local)
    hb.derivative_local hφ hK hS
  have hzero := (h f hf hfK hfS).2
  rw [hT.2] at hzero
  refine ⟨hT'.1,?_⟩
  rw [hT'.2]
  have hComm (d' : SpaceTime) : directional d (directional d' φ) = directional d' f :=
    funext fun z => directional_comm isOpen_univ d d' hφ.contDiffOn (mem_univ z)
  have hu' := hu.test_eq (directional (1,0) φ) (test_directional_smooth _ hφ)
    (hK.fderiv_apply ℝ _) ((directional_support _ _).trans hS)
  rw [hComm] at hu'
  change (∫ z, u' z*timePartial φ z) = -(∫ z, u z*timePartial f z) at hu'
  have hA' (i : Fin 3) :
      (∫ z, A' z i*directional (spatialDirection i) φ z) =
        -(∫ z, A z i*directional (spatialDirection i) f z) := by
    have hTest := (hA i).test_eq (directional (spatialDirection i) φ)
      (test_directional_smooth _ hφ) (hK.fderiv_apply ℝ _) ((directional_support _ _).trans hS)
    rw [hComm (spatialDirection i)] at hTest
    exact hTest
  rw [hu',Finset.sum_congr rfl (fun i _ => hA' i),Finset.sum_neg_distrib,hb.test_eq φ hφ hK hS]
  change -(∫ z, u z*timePartial f z) - -(∑ i : Fin 3, ∫ z, A z i*directional (spatialDirection i) f z)
    + -(∫ z, b z*f z) = 0
  linarith only [hzero]

/-- The derivative of the L² scalar flux need only be a distribution.
It remains in divergence form in the differentiated potential equation. -/
theorem WeakBalanceOn.potential_gradient {I : Set ℝ} (i : Fin 3)
    {u u' a b b' : SpaceTime → ℝ} (h : WeakBalanceOn I u 0 (a+b))
    (hu : IsSlabWeakSpatialDerivative I (axis i) u u')
    (hb : IsSlabWeakSpatialDerivative I (axis i) b b')
    (ha : LocallyIntegrableOn a (Prod.fst ⁻¹' I) volume) :
    WeakBalanceOn I u' (fun z => a z • axis i) b' := by
  intro φ hφ hK hS
  let d := spatialDirection i
  let f := directional d φ
  have hf : ContDiff ℝ ∞ f := test_directional_smooth d hφ
  have hfK : HasCompactSupport f := hK.fderiv_apply ℝ d
  have hfS : tsupport f ⊆ Prod.fst ⁻¹' I := (directional_support d φ).trans hS
  have hT := test_directional_smooth (1,0) hφ
  have hTK := hK.fderiv_apply ℝ ((1,0) : SpaceTime)
  have hTS := (directional_support ((1,0) : SpaceTime) φ).trans hS
  have hDeriv := hu.test_eq (directional (1,0) φ) hT hTK hTS
  have he (z : SpaceTime) : directional d (timePartial φ) z = timePartial f z :=
    directional_comm isOpen_univ d (1,0) hφ.contDiffOn (mem_univ z)
  change (∫ z, u' z*timePartial φ z) = -(∫ z, u z*directional d (timePartial φ) z) at hDeriv
  simp only [he] at hDeriv
  have hEq := (h f hf hfK hfS).2
  have iT : Integrable (fun z => u z*timePartial f z) volume := by
    change Integrable (fun z => u z*directional (1,0) f z) volume
    exact integrable_against_test hu.value_local (test_directional_smooth _ hf).continuous
      (hfK.fderiv_apply ℝ _) ((directional_support _ f).trans hfS)
  have iA := integrable_against_test ha hf.continuous hfK hfS
  have iB := integrable_against_test hb.value_local hf.continuous hfK hfS
  simp only [balanceTest,Pi.zero_apply,inner_zero_left,sub_zero,Pi.add_apply,add_mul,
    ← add_assoc] at hEq
  have hSum :
      (∫ z, u z*timePartial f z+a z*f z+b z*f z) =
        (∫ z, u z*timePartial f z)+(∫ z, a z*f z)+(∫ z, b z*f z) :=
    (integral_add (iT.add iA) iB).trans
      (congrArg (fun I : ℝ => I+(∫ z, b z*f z)) (integral_add iT iA))
  rw [hSum] at hEq
  have hTest : balanceTest u' (fun z => a z • axis i) b' φ =
      fun z => u' z*timePartial φ z - a z*f z + b' z*φ z := by
    funext z
    rw [balanceTest,real_inner_smul_left,real_inner_comm (spatialGradient φ z) (axis i),
      Newtonian.inner_axis,spatialGradient_coordinate (hφ.differentiable (by simp) z)]
  rw [hTest]
  have iT' : Integrable (fun z => u' z*timePartial φ z) volume :=
    integrable_against_test hu.derivative_local hT.continuous hTK hTS
  have iB' := integrable_against_test hb.derivative_local hφ.continuous hK hS
  refine ⟨(iT'.sub iA).add iB',?_⟩
  have hDifference :
      (∫ z, u' z*timePartial φ z-a z*f z+b' z*φ z) =
        (∫ z, u' z*timePartial φ z)-(∫ z, a z*f z)+(∫ z, b' z*φ z) :=
    (integral_add (iT'.sub iA) iB').trans
      (congrArg (fun I : ℝ => I+(∫ z, b' z*φ z)) (integral_sub iT' iA))
  rw [hDifference,hDeriv,hb.test_eq φ hφ hK hS]
  change -(∫ z, u z*timePartial f z)-(∫ z, a z*f z)+ -(∫ z, b z*f z) = 0
  linarith only [hEq]

/-- Moving a flux with known weak divergence into the scalar source
preserves the same distributional equation. -/
theorem WeakBalanceOn.divergence_to_source {I : Set ℝ}
    {u b : SpaceTime → ℝ} {A C : SpaceTime → Space} {D : Fin 3 → SpaceTime → ℝ}
    (h : WeakBalanceOn I u (A+C) b)
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hA : ∀ i : Fin 3, LocallyIntegrableOn (fun z => A z i) (Prod.fst ⁻¹' I) volume)
    (hb : LocallyIntegrableOn b (Prod.fst ⁻¹' I) volume)
    (hD : ∀ i : Fin 3, IsSlabWeakSpatialDerivative I (axis i) (fun z => C z i) (D i)) :
    WeakBalanceOn I u A (b+∑ i, D i) := by
  intro φ hφ hK hS
  let d (i : Fin 3) := directional (spatialDirection i) φ
  have hSum : ∀ s : Finset (Fin 3),
      LocallyIntegrableOn (∑ i ∈ s, D i) (Prod.fst ⁻¹' I) volume := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact locallyIntegrableOn_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hD i).derivative_local.add ih
  have hFlux (i : Fin 3) : LocallyIntegrableOn (fun z => (A+C) z i) (Prod.fst ⁻¹' I) volume := by
    have he : (fun z => (A+C) z i) = (fun z => A z i)+(fun z => C z i) :=
      funext fun z => by simp only [Pi.add_apply,PiLp.add_apply]
    rw [he]
    exact (hA i).add (hD i).value_local
  have hLeft := integral_balanceTest_eq (A := A+C) hu hFlux hb hφ hK hS
  have hRight := integral_balanceTest_eq (A := A) hu hA
    (hb.add (hSum Finset.univ)) hφ hK hS
  have hAdd (i : Fin 3) :
      (∫ z, (A+C) z i*d i z) = (∫ z, A z i*d i z)-(∫ z, D i z*φ z) := by
    have hd := test_directional_smooth (spatialDirection i) hφ
    have hdK := hK.fderiv_apply ℝ (spatialDirection i)
    have hdS := (directional_support (spatialDirection i) φ).trans hS
    have hAi := integrable_against_test (hA i) hd.continuous hdK hdS
    have hCi := integrable_against_test (hD i).value_local hd.continuous hdK hdS
    simp only [Pi.add_apply,PiLp.add_apply,add_mul]
    rw [integral_add hAi hCi,sub_eq_add_neg]
    have hTest := (hD i).test_eq φ hφ hK hS
    change (∫ z, D i z*φ z) = -(∫ z, C z i*d i z) at hTest
    rw [hTest,neg_neg]
  have hScal :
      (∫ z, (b+∑ i, D i) z*φ z) = (∫ z, b z*φ z)+∑ i, ∫ z, D i z*φ z := by
    have hI (i : Fin 3) := ((hD i).integrable_test hφ.continuous hK hS).2
    simp only [Pi.add_apply,Finset.sum_apply,add_mul,Finset.sum_mul]
    rw [integral_add (integrable_against_test hb hφ.continuous hK hS)
      (integrable_finsetSum Finset.univ (fun i _ => hI i)),
      integral_finsetSum _ (fun i _ => hI i)]
  have h₀ := (h φ hφ hK hS).2
  rw [hLeft.2,Finset.sum_congr rfl (fun i _ => hAdd i),Finset.sum_sub_distrib] at h₀
  refine ⟨hRight.1,?_⟩
  rw [hRight.2,hScal]
  linarith only [h₀]

/-- Weak differentiation obeys the product rule with a coefficient smooth
on the open slab. Only the test function must have compact support. -/
theorem IsSlabWeakSpatialDerivative.mul_smooth {I : Set ℝ} (hI : IsOpen I)
    {e : Space} {u u' a : SpaceTime → ℝ} (hu : IsSlabWeakSpatialDerivative I e u u')
    (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I)) :
    IsSlabWeakSpatialDerivative I e (fun z => u z*a z)
      (fun z => u' z*a z+u z*directional (0,e) a z) := by
  let O : Set SpaceTime := Prod.fst ⁻¹' I
  let d : SpaceTime := (0,e)
  have hO : IsOpen O := hI.preimage continuous_fst
  have hda := (directional_contDiffOn hO d ha).continuousOn
  have hValue := hu.value_local.mul_continuousOn ha.continuousOn hO.isLocallyClosed
  have hL := hu.derivative_local.mul_continuousOn ha.continuousOn hO.isLocallyClosed
  have hR := hu.value_local.mul_continuousOn hda hO.isLocallyClosed
  refine ⟨hValue,hL.add hR,?_⟩
  intro φ hφ hK hS
  let g (z : SpaceTime) := a z*φ z
  have hgS : tsupport g ⊆ O := tsupport_mul_subset_right.trans hS
  have hgK : HasCompactSupport g := hK.mul_left
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z ∈ O
    · exact (ha.contDiffAt (hO.mem_nhds hz)).mul hφ.contDiffAt
    · have hn : z ∈ (tsupport φ)ᶜ := fun hz' => hz (hS hz')
      have he : g =ᶠ[𝓝 z] 0 :=
        Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hn) fun y hy => by
          change a y*φ y = 0
          have hy₀ : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hy₀,mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hRule (z : SpaceTime) : directional d g z =
      a z*directional d φ z+directional d a z*φ z := by
    by_cases hz : z ∈ O
    · have ha' := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hφ' := hφ.differentiable (by simp) z
      simp only [g,directional,fderiv_fun_mul ha' hφ',add_apply,smul_apply,smul_eq_mul]
      ring
    · have hn : z ∉ tsupport φ := fun hz' => hz (hS hz')
      have hgn : z ∉ tsupport g := fun hz' => hz (hgS hz')
      simp only [directional,fderiv_of_notMem_tsupport ℝ hn,fderiv_of_notMem_tsupport ℝ hgn,
        zero_apply,image_eq_zero_of_notMem_tsupport hn,mul_zero,add_zero]
  have h₀ := hu.test_eq g hg hgK hgS
  have hiL := integrable_against_test hL hφ.continuous hK hS
  have hiR := integrable_against_test hR hφ.continuous hK hS
  have hiV := integrable_against_test hValue (test_directional_smooth d hφ).continuous
    (hK.fderiv_apply ℝ d) ((directional_support d φ).trans hS)
  have heL : (fun z => u' z*g z) = (fun z => u' z*a z*φ z) :=
    funext fun z => (mul_assoc ..).symm
  have heR : (fun z => u z*directional d g z) =
      (fun z => (u z*a z)*directional d φ z+(u z*directional d a z)*φ z) := by
    funext z
    rw [hRule,mul_add,mul_assoc,mul_assoc]
  rw [heL,heR,integral_add hiV hiR] at h₀
  simp_rw [add_mul]
  rw [integral_add hiL hiR]
  linarith only [h₀]

set_option maxHeartbeats 5000000 in
private theorem slabWeakSpatialDerivative_of_slice_tests {I : Set ℝ} (hI : MeasurableSet I)
    {e : Space} {u u' : SpaceTime → ℝ}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hu' : LocallyIntegrableOn u' (Prod.fst ⁻¹' I) volume)
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict I), ∀ ψ : SpatialTest ℝ,
      (∫ x, u' (t,x)*ψ x) = -(∫ x, u (t,x)*fderiv ℝ (ψ : Space → ℝ) x e)) :
    IsSlabWeakSpatialDerivative I e u u' := by
  refine ⟨hu,hu',?_⟩
  intro φ hφ hK hS
  let d : SpaceTime := (0,e)
  have hD := directional_support d φ
  have hL := integrable_against_test hu' hφ.continuous hK hS
  have hR := integrable_against_test hu (test_directional_smooth d hφ).continuous
    (hK.fderiv_apply ℝ d) (hD.trans hS)
  change (∫ z, u' z*φ z ∂((volume : Measure ℝ).prod (volume : Measure Space))) =
    -(∫ z, u z*directional d φ z ∂((volume : Measure ℝ).prod (volume : Measure Space)))
  rw [integral_prod _ hL,integral_prod _ hR,← integral_neg]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hI).1 h] with t ht
  by_cases htI : t ∈ I
  · let g (x : Space) := φ (t,x)
    have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_const.prodMk contDiff_id)
    let K := Prod.snd '' tsupport φ
    have hC : IsCompact K := hK.isCompact.image continuous_snd
    have hgK : HasCompactSupport g := by
      apply hC.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hC.isClosed
      intro x hx
      exact ⟨(t,x),subset_tsupport φ hx,rfl⟩
    let ψ : SpatialTest ℝ := ⟨g,hg,hgK,fun _ _ => trivial⟩
    have hSlice (x : Space) : fderiv ℝ (ψ : Space → ℝ) x e = directional d φ (t,x) := by
      have h' := (hφ.differentiable (by simp) (t,x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)
      exact congrArg (fun L : Space →L[ℝ] ℝ => L e) h'.fderiv
    have hValue (x : Space) : ψ x = φ (t,x) := rfl
    simpa only [hSlice,hValue] using ht htI ψ
  · have hOut (x : Space) : (t,x) ∉ tsupport φ := fun hx => htI (hS hx)
    simp only [image_eq_zero_of_notMem_tsupport (hOut _),directional,
      fderiv_of_notMem_tsupport ℝ (hOut _),zero_apply,mul_zero,integral_zero,neg_zero]

/-- A weak derivative represented in L² on almost every spatial slice
is also the weak derivative on the slab. -/
theorem IsSlabWeakSpatialDerivative.of_slice {I : Set ℝ} (hI : MeasurableSet I)
    {e : Space} {u u' : SpaceTime → ℝ} {f f' : ℝ → HilbertSpatialL2 ℝ}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hu' : LocallyIntegrableOn u' (Prod.fst ⁻¹' I) volume)
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict I),
      IsSpatialWeakDerivative e (f t) (f' t) ∧
        (f t : Space → ℝ) =ᵐ[volume] (fun x => u (t,x)) ∧
        (f' t : Space → ℝ) =ᵐ[volume] (fun x => u' (t,x))) :
    IsSlabWeakSpatialDerivative I e u u' := by
  apply slabWeakSpatialDerivative_of_slice_tests hI hu hu'
  filter_upwards [h] with t ht
  obtain ⟨hDt,hft,hft'⟩ := ht
  intro ψ
  let ψ' : SpatialTest ℝ := TestFunction.lineDerivCLM ℝ e ψ
  have hSlice (x : Space) : ψ' x = fderiv ℝ (ψ : Space → ℝ) x e := by
    change (TestFunction.lineDerivCLM ℝ e ψ : SpatialTest ℝ) x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hFirst : (∫ x, u' (t,x)*ψ x) = ⟪f' t,spatialTestL2 ψ⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hft',spatialTestL2_ae ψ] with x h₁ h₂
    simp only [h₁,h₂,Real.inner_apply]
  have hSecond : (∫ x, u (t,x)*fderiv ℝ (ψ : Space → ℝ) x e) = ⟪f t,spatialTestL2 ψ'⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hft,spatialTestL2_ae ψ'] with x h₁ h₂
    simp only [h₁,h₂,Real.inner_apply,hSlice]
  rw [hFirst,hSecond]
  exact hDt ψ

open Helmholtz in
/-- A homogeneous Sobolev potential may be merely L⁶ on each spatial slice.
Its L² gradient still represents its spatial derivative in slab tests. -/
theorem IsSlabWeakSpatialDerivative.of_potential {I : Set ℝ} (hI : MeasurableSet I)
    {e : Space} {u : SpaceTime → ℝ} {q : SpaceTime → Space}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hq : LocallyIntegrableOn (fun z => ⟪q z,e⟫) (Prod.fst ⁻¹' I) volume)
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict I), ∃ (f : Potential) (g : Fields volume),
      (f,g) ∈ homogeneousSpace (volume : Measure Space) ∧
        (f : Space → ℝ) =ᵐ[volume] (fun x => u (t,x)) ∧
        (g : Space → Space) =ᵐ[volume] (fun x => q (t,x))) :
    IsSlabWeakSpatialDerivative I e u (fun z => ⟪q z,e⟫) := by
  apply slabWeakSpatialDerivative_of_slice_tests hI hu hq
  filter_upwards [h] with t ht
  obtain ⟨f,g,hPair,hf,hg⟩ := ht
  intro ψ
  have hW := weak_gradient (μ := (volume : Measure Space)) (k := 1) (by simp) hPair ψ e
  have hFirst : (∫ x, ⟪q (t,x),e⟫*ψ x) = ∫ x, ⟪g x,e⟫*ψ x := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp only [hx]
  have hSecond : (∫ x, u (t,x)*fderiv ℝ (ψ : Space → ℝ) x e) =
      ∫ x, f x*fderiv ℝ (ψ : Space → ℝ) x e := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simp only [hx]
  rw [hFirst,hSecond,hW,neg_neg]

open TimeSobolev Helmholtz in
/-- The actual homogeneous potentials in the acoustic energy solution
and its source have their indicated spatial weak gradient on the slab. -/
theorem Variables.Sobolev.potential_isSlabWeakSpatialDerivative {T : ℝ} {U : Variables ℝ}
    (h : U.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 ((timeMeasure T).prod (volume : Measure Space))) (e : Space) :
    IsSlabWeakSpatialDerivative (Ioo 0 T) e U.potential (fun z => ⟪U.q z,e⟫) := by
  let I := Ioo (0:ℝ) T
  let τ := timeMeasure T
  let σ := τ.prod (volume : Measure Space)
  have hμ : (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' I) ≤ σ := by
    rw [show σ = (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' Ioc 0 T) from
      timeSlab_prod_eq_restrict T]
    exact Measure.restrict_mono (preimage_mono Ioo_subset_Ioc_self) le_rfl
  have hΦ := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((h.potential_locallyIntegrable hQ).mono_measure hμ)
  have hG : MemLp (fun z => ⟪U.q z,e⟫) 2 σ :=
    ((innerSL ℝ (E := Space)).flip e).comp_memLp' hQ
  have hQ' := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hG.locallyIntegrable (by norm_num)).mono_measure hμ)
  apply IsSlabWeakSpatialDerivative.of_potential measurableSet_Ioo hΦ hQ'
  have hτ : (volume : Measure ℝ).restrict I ≤ τ :=
    Measure.restrict_mono Ioo_subset_Ioc_self le_rfl
  filter_upwards [ae_mono hτ h.slices] with t ht
  obtain ⟨g,hg,hφ⟩ := ht
  exact ⟨potentialOf g,g.val,potentialOf_mem g,hφ.symm,hg.symm⟩

end ChaplyginBlowup.Acoustic
