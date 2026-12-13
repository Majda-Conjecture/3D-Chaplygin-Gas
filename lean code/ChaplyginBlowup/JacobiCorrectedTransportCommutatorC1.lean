import ChaplyginBlowup.AcousticSpatialWeakProductC1
import ChaplyginBlowup.JacobiCorrectedTransportCommutator
import ChaplyginBlowup.VolumeMaterialAdjointContinuous

/-! Commute the same physical weak equation with spatial derivatives.
Every coefficient word needs only a first joint derivative, and
the differentiated divergence cancels the matching flux terms. -/

noncomputable section

open Set Finset MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Distributions

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 4000000 in
/-- For Dz = F the material derivative of the spatial word of z is
the same word of F minus the nonempty-coefficient Leibniz sum.
Both sides use distributional derivatives on the original time interval. -/
theorem weak_material_spatialWord_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {v : SpaceTime → Space}
    (ha : ∀ (i : Fin 3) (l : List Space), ContDiffOn ℝ 1
      (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I))
    (hdiv : ∀ l : List Space, ContDiffOn ℝ 1
      (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (spatialDivergence v)) (Prod.fst ⁻¹' I))
    (hDiv : ∀ (l : List Space) (y : SpaceTime), y.1 ∈ I →
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (spatialDivergence v) y =
      ∑ i : Fin 3, orderedDerivative ((axis i::l).map fun e => ((0,e) : SpaceTime)) (fun w => v w i) y)
    (u F : List Space → SpaceTime → ℝ) (m : ℕ)
    (hDer : ∀ l : List Space, l.length < m → ∀ d : Space,
      IsSlabWeakSpatialDerivative I d (u l) (u (d::l)) ∧
      IsSlabWeakSpatialDerivative I d (F l) (F (d::l)))
    (hEq : WeakBalanceOn I (u []) (fun z => -(u [] z) • v z)
      (fun z => F [] z+u [] z*spatialDivergence v z)) (l : List Space) (hl : l.length ≤ m) :
    WeakBalanceOn I (u l) (fun z => -(u l z) • v z)
      (fun z => F l z+u l z*spatialDivergence v z -
        ∑ i : Fin 3, weakSpatialFluxCommutator (fun y => v y i) (fun j => u (axis i::j)) l z) := by
  let O : Set SpaceTime := Prod.fst ⁻¹' I
  have hO : IsOpen O := hI.preimage continuous_fst
  let a (i : Fin 3) (z : SpaceTime) := v z i
  let flux (k : List Space) (z : SpaceTime) : Space :=
    WithLp.toLp 2 (fun i => -weakSpatialProductWord (a i) u k z)
  let source (k : List Space) := F k+weakSpatialProductWord (spatialDivergence v) u k
  have hAll (k : List Space) : k.length ≤ m → WeakBalanceOn I (u k) (flux k) (source k) := by
    induction k with
    | nil =>
      intro _
      apply hEq.congr_time (fun _ _ => rfl)
      · intro z _
        ext i
        simp [flux,a,mul_comm,smul_eq_mul]
      · intro z _
        simp [source]
    | cons d k ih =>
      intro hle
      have hk : k.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hle
      apply (ih hk.le).spatialDerivative (hDer k hk d).1
      · intro i
        exact (weakSpatialProductWord_derivative_contDiffOne hI (ha i)
          (fun j hj => (hDer j (hj.trans_lt hk) d).1)).neg
      · exact (hDer k hk d).2.add (weakSpatialProductWord_derivative_contDiffOne hI hdiv
          (fun j hj => (hDer j (hj.trans_lt hk) d).1))
  cases l with
  | nil =>
    simpa [weakSpatialFluxCommutator,commutatorPartitions,derivativePartitions] using hEq
  | cons d k =>
    let l := d::k
    have hk : k.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let b (i : Fin 3) (j : List Space) := orderedDerivative (j.map fun e => ((0,e) : SpaceTime)) (a i)
    let C₁ (i : Fin 3) := weakSpatialFluxCommutator (a i) (fun j => u (axis i::j)) l
    let C₂ (i : Fin 3) := ((commutatorPartitions l).map fun p z => u p.2 z*b i (axis i::p.1) z).sum
    let V (z : SpaceTime) := -(u l z) • v z
    let C (z : SpaceTime) : Space := WithLp.toLp 2 (fun i => -weakSpatialFluxCommutator (a i) u l z)
    have hSplit : WeakBalanceOn I (u l) (V+C) (source l) := by
      apply (hAll l hl).congr_time (fun _ _ => rfl) _ (fun _ _ => rfl)
      intro z _
      ext i
      change -weakSpatialProductWord (a i) u l z =
        -(u l z)*(a i z)+(-weakSpatialFluxCommutator (a i) u l z)
      rw [weakSpatialProductWord_split,Pi.add_apply]
      ring
    have hu := (hDer k hk d).1.derivative_local
    have hV (i : Fin 3) : LocallyIntegrableOn (fun z => V z i) O volume := by
      have heq : (fun z => V z i) = -(fun z => u (d::k) z*a i z) := by
        funext z
        change -(u (d::k) z)*(a i z) = -(u (d::k) z*(a i z))
        rw [neg_mul]
      rw [heq]
      exact (hu.mul_continuousOn (ha i []).continuousOn hO.isLocallyClosed).neg
    have hb : LocallyIntegrableOn (source l) O volume := (hDer k hk d).2.derivative_local.add
      (weakSpatialProductWord_derivative_contDiffOne hI hdiv (l := k) (e := d) (fun j hj => (hDer j (hj.trans_lt hk) d).1)).derivative_local
    have hC (i : Fin 3) : IsSlabWeakSpatialDerivative I (axis i) (fun z => C z i) (-(C₁ i+C₂ i)) :=
      (weakSpatialFluxCommutator_derivative_contDiffOne hI (ha i) (l := l)
        (fun j hj => (hDer j (hj.trans_le hl) (axis i)).1)).neg
    have hFinal := hSplit.divergence_to_source hu hV hb hC
    apply hFinal.congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z hz
    have hCancel (ps : List (List Space × List Space)) :
        ((ps.map (fun p (y : SpaceTime) => u p.2 y*
          orderedDerivative (p.1.map fun e => ((0,e) : SpaceTime)) (spatialDivergence v) y)).sum) z =
        ∑ i : Fin 3, ((ps.map (fun p (y : SpaceTime) => u p.2 y*b i (axis i::p.1) y)).sum) z := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons,List.sum_cons,Pi.add_apply,Finset.sum_add_distrib]
        rw [hDiv p.1 z hz,Finset.mul_sum,ih]
    have he : weakSpatialFluxCommutator (spatialDivergence v) u l z = ∑ i, C₂ i z :=
      hCancel (commutatorPartitions l)
    change source l z+(∑ i : Fin 3, -(C₁ i+C₂ i)) z =
      F l z+u l z*spatialDivergence v z-∑ i, C₁ i z
    simp only [source,Pi.add_apply,weakSpatialProductWord_split,Finset.sum_apply,Pi.neg_apply,
      he,Finset.sum_neg_distrib,Finset.sum_add_distrib]
    ring

private theorem materialAdjoint_of_scalarBalance {T : ℝ} {v : SpaceTime → Space}
    {r F : SpaceTime → ℝ} (hF : MemLp F 2 (slabVolume T))
    (h : WeakBalanceOn (Ioo 0 T) r (fun y => -(r y) • v y)
      (fun y => F y+r y*spatialDivergence v y)) (φ : 𝓓(slabInterior T,ℝ)) :
    (∫ y, r y*(materialDerivative v (φ : SpaceTime → ℝ) y+spatialDivergence v y*φ y) ∂slabVolume T)+
      (∫ y, F y*φ y ∂slabVolume T) = 0 := by
  let B := balanceTest r (fun y => -(r y) • v y) (fun y => F y+r y*spatialDivergence v y) φ
  obtain ⟨hi,hz⟩ := h φ φ.contDiff φ.hasCompactSupport (fun _ hy => (φ.tsupport_subset hy).1)
  have hB : Integrable B (slabVolume T) := hi.mono_measure Measure.restrict_le_self
  have hφ : MemLp (φ : SpaceTime → ℝ) 2 (slabVolume T) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hzero : (∫ y, B y ∂slabVolume T) = 0 := by
    change (∫ y in (slabInterior T : Set SpaceTime), B y) = 0
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hz
    intro y hy
    have hn : y ∉ tsupport (φ : SpaceTime → ℝ) := fun hmem => hy (φ.tsupport_subset hmem)
    simp [B,balanceTest,timePartial,spatialGradient,image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn]
  have he (y : SpaceTime) : r y*(materialDerivative v (φ : SpaceTime → ℝ) y+spatialDivergence v y*φ y) =
      B y-F y*φ y := by
    rw [materialDerivative_scalar (φ.contDiff.differentiable (by simp) y)]
    simp only [B,balanceTest,real_inner_smul_left]
    ring
  simp_rw [he]
  have hTest : Integrable (fun y => F y*φ y) (slabVolume T) := hF.integrable_mul hφ
  rw [integral_sub hB hTest,sub_add_cancel,hzero]

set_option maxHeartbeats 1600000 in
/-- The differentiated equation tested against an actual compact vector field.
The derivative supplied to the time trace is the differentiated forcing minus
the spatial transport commutator, component by component. -/
theorem volume_materialAdjoint_spatialWord_contDiffOne {T : ℝ} {v : SpaceTime → Space}
    (hv : ContinuousOn v (slabInterior T))
    (ha : ∀ (i : Fin 3) (l : List Space), ContDiffOn ℝ 1
      (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' Ioo 0 T))
    (hdiv : ∀ l : List Space, ContDiffOn ℝ 1
      (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (spatialDivergence v)) (Prod.fst ⁻¹' Ioo 0 T))
    (hDiv : ∀ (l : List Space) (y : SpaceTime), y.1 ∈ Ioo 0 T →
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) (spatialDivergence v) y =
      ∑ i : Fin 3, orderedDerivative ((axis i::l).map fun e => ((0,e) : SpaceTime)) (fun w => v w i) y)
    (r F : List Space → SpaceTime → Space) (m : ℕ)
    (hDer : ∀ k : List Space, k.length < m → ∀ d : Space, ∀ i : Fin 3,
      IsSlabWeakSpatialDerivative (Ioo 0 T) d (fun y => r k y i) (fun y => r (d::k) y i) ∧
      IsSlabWeakSpatialDerivative (Ioo 0 T) d (fun y => F k y i) (fun y => F (d::k) y i))
    (hEq : ∀ i : Fin 3, WeakBalanceOn (Ioo 0 T) (fun y => r [] y i) (fun y => -(r [] y i) • v y)
      (fun y => F [] y i+r [] y i*spatialDivergence v y))
    (l : List Space) (hl : l.length ≤ m) :
    let D (y : SpaceTime) : Space := WithLp.toLp 2 (fun i => F l y i-
      ∑ j : Fin 3, weakSpatialFluxCommutator (fun w => v w j) (fun k w => r (axis j::k) w i) l y)
    MemLp (r l) 2 (slabVolume T) → MemLp D 2 (slabVolume T) →
    ∀ ψ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r l y,materialDerivative v (ψ : SpaceTime → Space) y+spatialDivergence v y • ψ y⟫ ∂slabVolume T)+
      (∫ y, ⟪D y,ψ y⟫ ∂slabVolume T) = 0 := by
  intro D hr hD
  apply volume_materialAdjoint_of_scalar_tests_continuous hv ((hdiv []).continuousOn.mono fun _ hy => hy.1) hr hD
  intro i
  let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hDi : MemLp (fun y => D y i) 2 (slabVolume T) := proj.lipschitz.comp_memLp proj.map_zero hD
  apply materialAdjoint_of_scalarBalance hDi
  have h := weak_material_spatialWord_contDiffOne isOpen_Ioo ha hdiv hDiv (fun k y => r k y i)
    (fun k y => F k y i) m (fun k hk d => hDer k hk d i) (hEq i) l hl
  apply h.congr_time (fun _ _ => rfl) (fun _ _ => rfl)
  intro y _
  simp only [D]
  ring

end ChaplyginBlowup.Acoustic
