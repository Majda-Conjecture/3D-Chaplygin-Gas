import ChaplyginBlowup.ConjugatingWeightInterpolation
import ChaplyginBlowup.LagrangianFlowBounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The spatial change of variables for the Chaplygin weighted norm.
The Jacobian-density step follows OpenAI's EulerProof.lean at f9e8bc5
(EulerDeformationVolume). The passage to the Lp seminorm follows
Alpöge--Buckmaster, Ring3D/Rescale.lean at d012468. Here the inverse
Jacobian is variable, and the spatial weight also moves under the flow. -/

noncomputable section

open Filter Set Function MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem map_inverse_density {Y V : Space → Space}
    (hY : Continuous Y) (hV : ContDiff ℝ 1 V)
    (hYV : LeftInverse Y V) (hVY : LeftInverse V Y)
    {r : Space → ℝ≥0∞} (hr : Measurable r) :
    (volume.withDensity r).map Y = volume.withDensity
      (fun x => ENNReal.ofReal (|(fderiv ℝ V x).det|)*r (V x)) := by
  let J (x : Space) := ENNReal.ofReal (|(fderiv ℝ V x).det|)
  let ν := (volume : Measure Space).withDensity J
  let ϕ := r ∘ V
  have hVm := hV.continuous.measurable
  have hV' (x : Space) := (hV.differentiable (by simp) x).hasFDerivAt
  have hRange : range V = univ := hVY.surjective.range_eq
  have hMap : ν.map V = volume := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure Space))
      (s := univ) (f := V) (f' := fderiv ℝ V) MeasurableSet.univ.nullMeasurableSet
      (fun x _ => (hV' x).hasFDerivWithinAt) hYV.injective.injOn
    simpa only [J,ν,Measure.restrict_univ,image_univ,hRange] using h
  have hJ : Measurable J := ENNReal.measurable_ofReal.comp
    ((ContinuousLinearMap.continuous_det.comp
      (hV.continuous_fderiv (by norm_num))).abs.measurable)
  have hEq : (ν.withDensity ϕ).map V = volume.withDensity r := by
    ext s hs
    calc
      _ = ∫⁻ x in V ⁻¹' s, ϕ x ∂ν := by
        rw [Measure.map_apply hVm hs,withDensity_apply _ (hVm hs)]
      _ = ∫⁻ y in s, r y ∂(ν.map V) := (setLIntegral_map hs hr hVm).symm
      _ = _ := by rw [hMap,withDensity_apply _ hs]
  have hComp : Y ∘ V = id := funext hYV
  calc
    _ = Measure.map Y (Measure.map V (ν.withDensity ϕ)) :=
      congrArg (Measure.map Y) hEq.symm
    _ = ν.withDensity ϕ := by rw [Measure.map_map hY.measurable hVm,hComp,Measure.map_id]
    _ = _ := (withDensity_mul volume hJ (hr.comp hVm)).symm

set_option maxHeartbeats 5600000 in
/-- The volume change and the displacement of the actual radial weight
combine in one measure domination. The bound on the determinant is
evaluated on the true inverse map. -/
theorem map_conjugatingWeight_le_of_inverse {Y V : Space → Space}
    (hY : Continuous Y) (hV : ContDiff ℝ 1 V)
    (hYV : LeftInverse Y V) (hVY : LeftInverse V Y)
    {a R D J : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hD : ∀ y, ‖V y-y‖ ≤ D) (hJ : ∀ y, |(fderiv ℝ V y).det| ≤ J) :
    let w := fun y => (conjugatingWeight a R y)^2
    let C := (1+D/R)^(2*a)*J
    (densityMeasure w).map Y ≤ ENNReal.ofReal C • densityMeasure w := by
  intro w C
  let r (y : Space) := ENNReal.ofReal (w y)
  have hr : Measurable r := ENNReal.measurable_ofReal.comp
    (((conjugatingWeight_contDiff a R).pow 2).continuous.measurable)
  have hJ₀ : 0 ≤ J := (abs_nonneg _).trans (hJ 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hBase : 0 ≤ 1+D/R := by positivity
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hBase _) hJ₀
  change (volume.withDensity r).map Y ≤ ENNReal.ofReal C • volume.withDensity r
  rw [map_inverse_density hY hV hYV hVY hr, ← withDensity_smul _ hr]
  apply withDensity_mono
  refine Eventually.of_forall fun y => ?_
  change ENNReal.ofReal (|(fderiv ℝ V y).det|)*ENNReal.ofReal (w (V y)) ≤
    ENNReal.ofReal C*ENNReal.ofReal (w y)
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hW := pow_le_pow_left₀ (conjugatingWeight_pos a R (V y)).le
    (conjugatingWeight_le_of_displacement ha hR (hD y)) 2
  rw [mul_pow,← Real.rpow_natCast ((1+D/R)^a) 2,← Real.rpow_mul hBase] at hW
  norm_num at hW
  rw [mul_comm a (2:ℝ)] at hW
  calc
    _ ≤ J*((1+D/R)^(2*a)*w y) :=
      mul_le_mul (hJ y) hW (sq_nonneg _) hJ₀
    _ = _ := by dsimp only [C]; ring

variable {E : Type*} [NormedAddCommGroup E]

/-- Weighted composition with the actual flow maps Lp functions into
the same space. The measure comparison contributes the power 1/p. -/
theorem weighted_lpNorm_comp_of_map_le {Y : Space → Space}
    (hY : Measurable Y) {μ : Measure Space} {C : ℝ} (hC : 0 ≤ C)
    (hMap : μ.map Y ≤ ENNReal.ofReal C • μ)
    {f : Space → E} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (f ∘ Y) p μ ∧ lpNorm (f ∘ Y) p μ ≤ C^(1/p).toReal*lpNorm f p μ := by
  let c := ENNReal.ofReal C
  have hS : MemLp f p (c • μ) := hf.smul_measure ENNReal.ofReal_ne_top
  have hM : MemLp f p (μ.map Y) := hS.mono_measure hMap
  have hComp := hM.comp_of_map hY.aemeasurable
  refine ⟨hComp,?_⟩
  have h := (eLpNorm_mono_measure f hMap).trans (eLpNorm_smul_measure_le c f p μ)
  have hFin : c^(1/p).toReal*eLpNorm f p μ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hf.eLpNorm_lt_top
  rw [← toReal_eLpNorm hComp.1,← eLpNorm_map_measure hM.1 hY.aemeasurable,← toReal_eLpNorm hf.1]
  have hReal := ENNReal.toReal_mono hFin.ne h
  simpa only [smul_eq_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow,c,ENNReal.toReal_ofReal hC]
    using hReal

theorem weighted_lpNorm_comp_at_interpolationExponent {Y : Space → Space}
    (hY : Measurable Y) {μ : Measure Space} {C : ℝ} (hC : 0 ≤ C)
    (hMap : μ.map Y ≤ ENNReal.ofReal C • μ) {m j : ℕ} (hm : 0 < m)
    {f : Space → E} :
    let p := Sobolev.spatialInterpolationExponent m j
    let θ := (j:ℝ)/(m:ℝ)
    MemLp f p μ → MemLp (f ∘ Y) p μ ∧
      lpNorm (f ∘ Y) p μ ≤ (C^(1/2:ℝ))^θ*lpNorm f p μ := by
  intro p θ hf
  have hExp : ((1/p).toReal) = (1/2:ℝ)*θ := by
    change (1/(ENNReal.ofReal ((j:ℝ)/(2*(m:ℝ))))⁻¹).toReal = _
    rw [one_div,inv_inv,ENNReal.toReal_ofReal (by positivity : 0 ≤ (j:ℝ)/(2*(m:ℝ)))]
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    dsimp only [θ]
    field_simp
  obtain ⟨hLp,hL⟩ := weighted_lpNorm_comp_of_map_le hY hC hMap hf
  rw [hExp,Real.rpow_mul hC] at hL
  exact ⟨hLp,hL⟩

set_option maxHeartbeats 7100000 in
/-- The finite-order composition bound from OpenAI's
VolumeSobolevComposition.lean with domination of the transported
measure. The same spatial derivative is used in the pointwise estimate
and in the weighted norm. -/
theorem weighted_lpNorm_iteratedFDeriv_comp_of_map_le [NormedSpace ℝ E]
    {Y : Space → Space} {f : Space → E} (hY : ContDiff ℝ ∞ Y) (hf : ContDiff ℝ ∞ f)
    {μ : Measure Space} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hMap : μ.map Y ≤ ENNReal.ofReal C • μ) (n : ℕ)
    (hYD : ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i Y x‖ ≤ D^i)
    (hLp : ∀ i, i ≤ n → MemLp (iteratedFDeriv ℝ i f) 2 μ) :
    MemLp (iteratedFDeriv ℝ n (f ∘ Y)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ n (f ∘ Y)) 2 μ ≤
        ((n.factorial:ℝ)*D^n)*C^(1/2:ℝ)*
          ∑ i : Fin (n+1), lpNorm (iteratedFDeriv ℝ i.val f) 2 μ := by
  let g (i : Fin (n+1)) (x : Space) := ‖iteratedFDeriv ℝ i.val f (Y x)‖
  let G (x : Space) := ∑ i : Fin (n+1), g i x
  let L := (n.factorial:ℝ)*D^n
  let A := C^(1/2:ℝ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hG (i : Fin (n+1)) : MemLp (g i) 2 μ ∧
      lpNorm (g i) 2 μ ≤ A*lpNorm (iteratedFDeriv ℝ i.val f) 2 μ := by
    obtain ⟨hi,hN⟩ := weighted_lpNorm_comp_of_map_le hY.continuous.measurable hC hMap
      (hLp i.val (Nat.le_of_lt_succ i.isLt))
    refine ⟨hi.norm,?_⟩
    change lpNorm (fun x => ‖((iteratedFDeriv ℝ i.val f) ∘ Y) x‖) 2 μ ≤ _
    rw [lpNorm_norm hi.1]
    simpa only [A,show ((1/(2:ℝ≥0∞)).toReal) = (1/2:ℝ) by
      rw [ENNReal.toReal_div]
      norm_num]
      using hN
  have hFun : G = ∑ i : Fin (n+1), g i := funext fun x => by simp [G,Finset.sum_apply]
  have hGmem : MemLp G 2 μ := by
    rw [hFun]
    exact memLp_finsetSum' _ (fun i _ => (hG i).1)
  have hG₀ (x : Space) : 0 ≤ G x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (x : Space) : ‖iteratedFDeriv ℝ n (f ∘ Y) x‖ ≤ L*G x := by
    have h := norm_iteratedFDeriv_comp_le (contDiff_infty.mp hf n) (contDiff_infty.mp hY n) le_rfl x
      (C := G x) (D := D)
      (fun i hi => Finset.single_le_sum
        (f := fun j : Fin (n+1) => g j x) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1))))
      (fun i hi hle => hYD i hi hle x)
    exact h.trans_eq (by dsimp only [L]; ring)
  have hLG : MemLp (L • G) 2 μ := hGmem.const_smul L
  have hDcont := (contDiff_infty.mp (hf.comp hY) n).continuous_iteratedFDeriv'
  refine ⟨hLG.of_le hDcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_),?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hL (hG₀ x))]
    exact hb x
  calc
    _ ≤ lpNorm (L • G) 2 μ := lpNorm_mono_real hLG hb
    _ ≤ L*(∑ i : Fin (n+1), lpNorm (g i) 2 μ) := by
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hL,hFun]
      exact mul_le_mul_of_nonneg_left
        (lpNorm_sum_le (fun i _ => (hG i).1) (by norm_num)) hL
    _ ≤ L*(∑ i : Fin (n+1), A*lpNorm (iteratedFDeriv ℝ i.val f) 2 μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hG i).2) hL
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc]

theorem abs_det_spaceMap_le (L : Space →L[ℝ] Space) : |L.det| ≤ 6*‖L‖^3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M := LinearMap.toMatrix b b L.toLinearMap
  have entry (i j : Fin 3) : |M i j| ≤ ‖L‖ := by
    change |LinearMap.toMatrix b b L.toLinearMap i j| ≤ _
    rw [LinearMap.toMatrix_apply]
    change |b.repr (L (b j)) i| ≤ _
    have hBj : b j = axis j := by simp [b,axis,EuclideanSpace.basisFun_apply]
    rw [hBj]
    change |(L (axis j)) i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (L (axis j)) i).trans (by
      simpa only [show ‖axis j‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using L.le_opNorm (axis j))
  change |L.toLinearMap.det| ≤ _
  rw [← LinearMap.det_toMatrix b]
  have h := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) entry
  change |M.det| ≤ (Fintype.card (Fin 3)).factorial • ‖L‖^Fintype.card (Fin 3) at h
  simpa only [Fintype.card_fin,show (3:ℕ).factorial = 6 by decide,nsmul_eq_mul,Nat.cast_ofNat]
    using h

set_option maxHeartbeats 9500000 in
theorem lagrangianMass_mem_Icc_of_biLipschitz
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} {t : ℝ} {x : Space} {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hX : DifferentiableAt ℝ (fun y => X (t,y)) x)
    (hDet : 0 < (Piola.jacobian (fun y => X (t,y)) x).det)
    (hρ : ρ (flowLift X (t,x)) ∈ Icc A⁻¹ A)
    (J : Space →L[ℝ] Space) (hJ : (velocityJacobian X (t,x)).comp J = 1)
    (hForward : ‖velocityJacobian X (t,x)‖ ≤ K) (hBackward : ‖J‖ ≤ K) :
    lagrangianMass X ρ (t,x) ∈ Icc (A*(6*K^3))⁻¹ (A*(6*K^3)) := by
  let F := velocityJacobian X (t,x)
  let w := ρ (flowLift X (t,x))
  have hEq : (Piola.jacobian (fun y => X (t,y)) x).det = F.det := by
    rw [Piola.jacobian_eq_matrix hX,LinearMap.det_toMatrix] <;> rfl
  have hp : 0 < F.det := hEq ▸ hDet
  have hDetComp : F.det*J.det = 1 := by
    have h : F.toLinearMap.comp J.toLinearMap = LinearMap.id :=
      congrArg (fun L : Space →L[ℝ] Space => L.toLinearMap) hJ
    simpa only [LinearMap.det_comp,LinearMap.det_id] using
      congrArg (fun L : Space →ₗ[ℝ] Space => L.det) h
  have hInverse : J.det = F.det⁻¹ := by
    rw [← one_div,eq_div_iff hp.ne',mul_comm]
    exact hDetComp
  have hBound (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ K) :
      |L.det| ≤ 6*K^3 := (abs_det_spaceMap_le L).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 3) (by norm_num))
  have hKpos : 0 < 6*K^3 := by positivity
  have hFl : (6*K^3)⁻¹ ≤ F.det := (inv_le_comm₀ hKpos hp).mpr (by
    simpa only [hInverse,abs_of_pos (inv_pos.mpr hp)] using hBound J hBackward)
  have hFu : F.det ≤ 6*K^3 := by simpa only [abs_of_pos hp] using hBound F hForward
  have hw : lagrangianMass X ρ (t,x) = w*F.det := by unfold lagrangianMass; rw [hEq]
  rw [hw]
  refine ⟨?_,mul_le_mul hρ.2 hFu hp.le hA.le⟩
  rw [mul_inv]
  exact mul_le_mul hρ.1 hFl (inv_nonneg.mpr hKpos.le)
    ((inv_pos.mpr hA).le.trans hρ.1)

set_option maxHeartbeats 6600000 in
/-- Compare the spatial measure under the actual map between two times. -/
theorem map_conjugatingWeight_le_completeFlow {I : Type*} (X V : I → Space → Space)
    (hX : ∀ t, ContDiff ℝ 1 (X t)) (hV : ∀ t, ContDiff ℝ 1 (V t))
    (hXV : ∀ t, LeftInverse (X t) (V t)) (hVX : ∀ t, LeftInverse (V t) (X t))
    {K : ℝ} (hK : 1 ≤ K) (hKX : ∀ t x, ‖fderiv ℝ (X t) x‖ ≤ K)
    (hKV : ∀ t x, ‖fderiv ℝ (V t) x‖ ≤ K)
    (s t : I) {a R D : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hD : ∀ x, ‖X s (V t x)-x‖ ≤ D) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let H := (1+D/R)^(2*a)*(6*K^6)
    μ.map (X t ∘ V s) ≤ ENNReal.ofReal H • μ := by
  let Y := X t ∘ V s
  let W := X s ∘ V t
  have hY : Continuous Y := (hX t).continuous.comp (hV s).continuous
  have hW : ContDiff ℝ 1 W := (hX s).comp (hV t)
  have hYW : LeftInverse Y W := by
    intro x
    change X t (V s (X s (V t x))) = x
    rw [hVX s,hXV t]
  have hWY : LeftInverse W Y := by
    intro x
    change X s (V t (X t (V s x))) = x
    rw [hVX t,hXV s]
  have hK₀ := zero_le_one.trans hK
  have hWJ (x : Space) : |(fderiv ℝ W x).det| ≤ 6*K^6 := by
    have hWX := ((hX s).differentiable (by simp) (V t x))
    have hWV := ((hV t).differentiable (by simp) x)
    have hN : ‖fderiv ℝ W x‖ ≤ K^2 := by
      change ‖fderiv ℝ (X s ∘ V t) x‖ ≤ _
      rw [fderiv_comp x hWX hWV,pow_two]
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul (hKX _ _) (hKV _ _) (norm_nonneg _) hK₀)
    exact (abs_det_spaceMap_le (fderiv ℝ W x)).trans <| by
      rw [show K^6 = (K^2)^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 3) (by norm_num)
  exact map_conjugatingWeight_le_of_inverse hY hW hYW hWY ha hR hD hWJ

set_option maxHeartbeats 6600000 in
/-- Apply the weighted change of variables to a map from one time to
another, expressed through the initialized flow and its actual inverse. -/
theorem weighted_lpNorm_comp_completeFlow {I : Type*} (X V : I → Space → Space)
    (hX : ∀ t, ContDiff ℝ 1 (X t)) (hV : ∀ t, ContDiff ℝ 1 (V t))
    (hXV : ∀ t, LeftInverse (X t) (V t)) (hVX : ∀ t, LeftInverse (V t) (X t))
    {K : ℝ} (hK : 1 ≤ K) (hKX : ∀ t x, ‖fderiv ℝ (X t) x‖ ≤ K)
    (hKV : ∀ t x, ‖fderiv ℝ (V t) x‖ ≤ K)
    (s t : I) {a R D : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hD : ∀ x, ‖X s (V t x)-x‖ ≤ D) {p : ℝ≥0∞} {f : Space → E} :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let H := (1+D/R)^(2*a)*(6*K^6)
    MemLp f p μ →
    MemLp (f ∘ X t ∘ V s) p μ ∧
      lpNorm (f ∘ X t ∘ V s) p μ ≤ H^(1/p).toReal*lpNorm f p μ := by
  intro μ H hf
  have hY : Continuous (X t ∘ V s) := (hX t).continuous.comp (hV s).continuous
  have hM := map_conjugatingWeight_le_completeFlow X V hX hV hXV hVX hK hKX hKV s t ha hR hD
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  exact weighted_lpNorm_comp_of_map_le hY.measurable hH hM hf

end ChaplyginBlowup.Acoustic
