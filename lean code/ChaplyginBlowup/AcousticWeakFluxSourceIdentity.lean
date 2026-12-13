import ChaplyginBlowup.AcousticWeakOrderedFluxBudget

/-! The quantities bounded by the radial estimate are exactly the terms
in the differentiated weak mass and acoustic-potential balances. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def weakFluxFirstTerm {n : ℕ} (I : Fin (n+1) → Fin 3) (e : Space)
    (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  ∑ k : Fin (n+1), u (e::List.ofFn (fun j => axis (k.removeNth I j))) z *
    directional (spatialDirection (I k)) a z

def weakFluxDerivativeRemainder {n : ℕ} (I : Fin (n+1) → Fin 3) (e : Space)
    (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ) : SpaceTime → ℝ :=
  let l := List.ofFn (fun j => axis (I j))
  let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
  (((derivativePartitions l).filter (fun p => decide (2 ≤ p.1.length))).map
      (fun p z => u (e::p.2) z*A p.1 z)).sum +
    ((commutatorPartitions l).map (fun p z => u p.2 z*A (e::p.1) z)).sum

theorem weakSpatialFluxCommutator_derivative_coordinate {I₀ : Set ℝ} (hI₀ : IsOpen I₀)
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I₀))
    {u : List Space → SpaceTime → ℝ} {e : Space} {n : ℕ} (I : Fin (n+1) → Fin 3)
    (hu : ∀ j : List Space, j.length < n+1 → IsSlabWeakSpatialDerivative I₀ e (u j) (u (e::j))) :
    IsSlabWeakSpatialDerivative I₀ e (weakSpatialFluxCommutator a u (List.ofFn (fun j => axis (I j))))
      (weakFluxFirstTerm I e a u+weakFluxDerivativeRemainder I e a u) := by
  exact weakSpatialFluxCommutator_derivative_single hI₀ ha e (fun j => axis (I j)) hu

private theorem direction_projected_vector {v : SpaceTime → Space} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (e : SpaceTime) (i : Fin 3) :
    directional e (fun w => v w i) z = directional e v z i :=
  directional_map (EuclideanSpace.proj i) e hv

theorem weakScalarFluxFirstSlot_is_commutator {n : ℕ} (I : Fin (n+1) → Fin 3) (d : Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (U : List Space → Variables ℝ) :
    weakAcousticFluxFirstSlot I d (fun w => scalarFluxMap (c w) (v w)) U z =
      weakFluxFirstTerm I (axis d) (fun w => (c w)^3) (fun l => (U l).p) z -
        ∑ i : Fin 3, weakFluxFirstTerm I (axis d) (fun w => v w i) (fun l w => (U l).q w i) z := by
  rw [weakAcousticScalarFluxFirstSlot_eq I d hc hv]
  simp only [weakFluxFirstTerm,Finset.sum_sub_distrib,PiLp.inner_apply,Real.inner_apply,
    direction_projected_vector hv]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin (n+1))))]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _

theorem weakVectorFluxFirstSlot_is_commutator {n : ℕ} (I : Fin (n+1) → Fin 3) (d i : Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hc₀ : c z ≠ 0)
    (U : List Space → Variables ℝ) :
    weakAcousticFluxFirstSlot I d (fun w => vectorFluxMap (c w) (v w)) U z i =
      weakFluxFirstTerm I (axis d) (fun w => (c w)⁻¹) (fun l w => (U l).q w i) z -
        weakFluxFirstTerm I (axis d) (fun w => v w i) (fun l => (U l).p) z := by
  rw [weakAcousticVectorFluxFirstSlot_eq I d hc hv hc₀]
  unfold weakFluxFirstTerm
  change (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (_) = _
  rw [map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_sub,map_smul,smul_eq_mul,direction_projected_vector hv]
  let A := directional (spatialDirection (I k)) (fun w => (c w)⁻¹) z
  let V := U (axis d::List.ofFn (fun j => axis (k.removeNth I j)))
  let w := directional (spatialDirection (I k)) v z
  change A*V.q z i-V.p z*w i = V.q z i*A-V.p z*w i
  rw [mul_comm A]

def weakAcousticScalarCommutator (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : List Space → Variables ℝ) (l : List Space) : SpaceTime → ℝ :=
  weakSpatialFluxCommutator (fun z => (c z)^3) (fun j => (U j).p) l -
    ∑ i : Fin 3, weakSpatialFluxCommutator (fun z => v z i) (fun j z => (U j).q z i) l

def weakAcousticVectorCommutator (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : List Space → Variables ℝ) (l : List Space) (i : Fin 3) : SpaceTime → ℝ :=
  weakSpatialFluxCommutator (fun z => (c z)⁻¹) (fun j z => (U j).q z i) l -
    weakSpatialFluxCommutator (fun z => v z i) (fun j => (U j).p) l

def scalarFluxDerivativeRemainder {n : ℕ} (J : Fin (n+1) → Fin 3) (d : Fin 3)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : List Space → Variables ℝ) :
    SpaceTime → ℝ :=
  weakFluxDerivativeRemainder J (axis d) (fun z => (c z)^3) (fun j => (U j).p) -
    ∑ i : Fin 3, weakFluxDerivativeRemainder J (axis d) (fun z => v z i) (fun j z => (U j).q z i)

def vectorFluxDerivativeRemainder {n : ℕ} (J : Fin (n+1) → Fin 3) (d i : Fin 3)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : List Space → Variables ℝ) :
    SpaceTime → ℝ :=
  weakFluxDerivativeRemainder J (axis d) (fun z => (c z)⁻¹) (fun j z => (U j).q z i) -
    weakFluxDerivativeRemainder J (axis d) (fun z => v z i) (fun j => (U j).p)

theorem IsSlabWeakSpatialDerivative.congr_derivative {I : Set ℝ} (hI : MeasurableSet I)
    {e : Space} {u D D' : SpaceTime → ℝ} (h : IsSlabWeakSpatialDerivative I e u D)
    (hD : EqOn D D' (Prod.fst ⁻¹' I)) : IsSlabWeakSpatialDerivative I e u D' := by
  have hae : D =ᵐ[(volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' I)] D' :=
    (ae_restrict_mem (hI.preimage measurable_fst)).mono (fun _ hz => hD hz)
  refine ⟨h.value_local,(locallyIntegrableOn_congr hae).mp h.derivative_local,?_⟩
  intro φ hφ hK hS
  have he (z : SpaceTime) : D z*φ z = D' z*φ z := by
    by_cases hz : z ∈ Prod.fst ⁻¹' I
    · rw [hD hz]
    · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hS hz'))
      simp only [hφz,mul_zero]
  exact (integral_congr_ae (Eventually.of_forall he)).symm.trans (h.test_eq φ hφ hK hS)

theorem weakAcousticScalarCommutator_derivative {I : Set ℝ} (hI : IsOpen I)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {n : ℕ}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' I)) (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' I))
    (J : Fin (n+1) → Fin 3) (d : Fin 3) (U : List Space → Variables ℝ)
    (hp : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (U l).p (U (axis d::l)).p)
    (hq : ∀ i (l : List Space), l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (fun z => (U l).q z i) (fun z => (U (axis d::l)).q z i)) :
    let l := List.ofFn (fun j => axis (J j))
    let K z := weakAcousticFluxFirstSlot J d (fun w => scalarFluxMap (c w) (v w)) U z
    IsSlabWeakSpatialDerivative I (axis d) (weakAcousticScalarCommutator c v U l)
      (K+scalarFluxDerivativeRemainder J d c v U) := by
  intro l K
  have hV (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => v z i) (Prod.fst ⁻¹' I) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have h := (weakSpatialFluxCommutator_derivative_coordinate hI (hc.pow 3) J hp).sub
    (weakSpatialDerivative_finsetSum Finset.univ fun i _ =>
      weakSpatialFluxCommutator_derivative_coordinate hI (hV i) J (hq i))
  apply h.congr_derivative hI.measurableSet
  intro z hz
  have ho := (hI.preimage continuous_fst).mem_nhds hz
  rw [Pi.add_apply,show K z = _ from weakScalarFluxFirstSlot_is_commutator J d
    ((hc.contDiffAt ho).differentiableAt (by simp)) ((hv.contDiffAt ho).differentiableAt (by simp)) U]
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,scalarFluxDerivativeRemainder,
    Finset.sum_add_distrib]
  ring

theorem weakAcousticVectorCommutator_derivative {I : Set ℝ} (hI : IsOpen I)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {n : ℕ}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' I)) (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' I))
    (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (J : Fin (n+1) → Fin 3) (d i : Fin 3) (U : List Space → Variables ℝ)
    (hp : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (U l).p (U (axis d::l)).p)
    (hq : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (fun z => (U l).q z i) (fun z => (U (axis d::l)).q z i)) :
    let l := List.ofFn (fun j => axis (J j))
    let G z := weakAcousticFluxFirstSlot J d (fun w => vectorFluxMap (c w) (v w)) U z i
    IsSlabWeakSpatialDerivative I (axis d) (weakAcousticVectorCommutator c v U l i)
      (G+vectorFluxDerivativeRemainder J d i c v U) := by
  intro l G
  have hV : ContDiffOn ℝ ∞ (fun z => v z i) (Prod.fst ⁻¹' I) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have hInv : ContDiffOn ℝ ∞ (fun z => (c z)⁻¹) (Prod.fst ⁻¹' I) := hc.inv hc₀
  have h := (weakSpatialFluxCommutator_derivative_coordinate hI hInv J hq).sub
    (weakSpatialFluxCommutator_derivative_coordinate hI hV J hp)
  apply h.congr_derivative hI.measurableSet
  intro z hz
  have ho := (hI.preimage continuous_fst).mem_nhds hz
  rw [Pi.add_apply,show G z = _ from weakVectorFluxFirstSlot_is_commutator J d i
    ((hc.contDiffAt ho).differentiableAt (by simp)) ((hv.contDiffAt ho).differentiableAt (by simp)) (hc₀ z hz) U]
  simp only [Pi.add_apply,Pi.sub_apply,vectorFluxDerivativeRemainder]
  ring

end ChaplyginBlowup.Acoustic
