import ChaplyginBlowup.ClosedFlowFullMapJets
import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise
import ChaplyginBlowup.WeightedFlowMatrixPointwise
import ChaplyginBlowup.WeightedFlowShiftedJacobianOrderEnvelope

/-! At time rate zero, the complete flow gives both displacements and
both shifted matrices in the same physical derivative class. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 18000000 in
theorem exists_closedFlow_spatialClass_of_displacement_bounds :
    ∃ Cspace : ℝ, 1 ≤ Cspace ∧ ∀ {T a R C G : ℝ},
      0 < T → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ C → 1 ≤ G → ∀ (Φ : ℝ → Space ≃ₜ Space),
      let I := Icc (0:ℝ) T
      let X (z : SpaceTime) := Φ z.1 z.2
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let bound (m : ℕ) := Real.exp (C*G*((m:ℝ)+1)^16)
      (∀ x, Φ 0 x = x) →
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ (t : I) x, ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ Real.exp (C*G) ∧
        ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ Real.exp (C*G)) →
      (∀ t : I, μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (s t : I) (m : ℕ), let U := iteratedFDeriv ℝ m (fun x => Φ t ((Φ s).symm x)-x)
        MemLp U 2 μ ∧ lpNorm U 2 μ ≤ bound m) →
      ∀ (t : I),
        let Uf (x : Space) := Φ t x-x
        let Ur (x : Space) := (Φ t).symm x-x
        let F (x : Space) := velocityJacobian X (t,x)-1
        let Q (x : Space) := inverseFlowJacobian X (t,x)-1
        let cap (m : ℕ) := Real.exp (Cspace*C*G*((m:ℝ)+1)^16)
        ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Q ∧
        (∀ m : ℕ, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (Φ t : Space → Space) x‖ ≤ cap m ∧
          ‖iteratedFDeriv ℝ m ((Φ t).symm : Space → Space) x‖ ≤ cap m) ∧
        ∀ m : ℕ,
          let U₁ := iteratedFDeriv ℝ m Uf
          let U₂ := iteratedFDeriv ℝ m Ur
          let Fm := iteratedFDeriv ℝ m F
          let Qm := iteratedFDeriv ℝ m Q
          (MemLp U₁ 2 μ ∧ lpNorm U₁ 2 μ ≤ cap m ∧ ∀ x, χ x*‖U₁ x‖ ≤ cap m) ∧
          (MemLp U₂ 2 μ ∧ lpNorm U₂ 2 μ ≤ cap m ∧ ∀ x, χ x*‖U₂ x‖ ≤ cap m) ∧
          (MemLp Fm 2 μ ∧ lpNorm Fm 2 μ ≤ cap m ∧ ∀ x, χ x*‖Fm x‖ ≤ cap m) ∧
          MemLp Qm 2 μ ∧ lpNorm Qm 2 μ ≤ cap m ∧ ∀ x, χ x*‖Qm x‖ ≤ cap m := by
  obtain ⟨Cvec,hVec,embedVec⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := Space)
  obtain ⟨Cmat,hMat,embedMat⟩ := exists_weightedFlowMatrixPointwise_of_orderEnvelope
  let D := ((2:ℝ)^17+7)*(2:ℝ)^16
  let S := Cmat*(D*Cvec)
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  have hDvec : 1 ≤ D*Cvec := one_le_mul_of_one_le_of_one_le hD hVec
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hMat hDvec
  refine ⟨S,hS,?_⟩
  intro T a R C G hT ha ha' hR hC hG Φ I X χ μ bound hInit hFaces hLow hMap hDisp
    t Uf Ur F Q cap
  let C₁ := Cvec*C
  let C₂ := D*C₁
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le hVec hC
  have hC₂ : 1 ≤ C₂ := one_le_mul_of_one_le_of_one_le hD hC₁
  have hC₀ : C ≤ C₁ := le_mul_of_one_le_left (zero_le_one.trans hC) hVec
  have hIncrease : C₁ ≤ C₂ := le_mul_of_one_le_left (zero_le_one.trans hC₁) hD
  have hFinish : C₂ ≤ S*C := by
    have h := le_mul_of_one_le_left (zero_le_one.trans hC₂) hMat
    simpa only [S,C₂,C₁,mul_assoc] using h
  have widen {A B : ℝ} (h : A ≤ B) (m : ℕ) : Real.exp (A*G*((m:ℝ)+1)^16) ≤
      Real.exp (B*G*((m:ℝ)+1)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hG)) (by positivity))
  have hχ (x : Space) : 1 ≤ χ x := by
    change 1 ≤ (1+‖x‖^2/R^2)^((a:ℝ)/2)
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
  let s : I := ⟨0,⟨le_rfl,hT.le⟩⟩
  have hInverse0 (x : Space) : (Φ 0).symm x = x := by
    exact (hInit ((Φ 0).symm x)).symm.trans ((Φ 0).apply_symm_apply x)
  have hFace {u : Space → Space} (hu : ContDiff ℝ ∞ u) :
      ContDiff ℝ ∞ (fun x => u x-x) := hu.sub contDiff_id
  have hUf (m : ℕ) : MemLp (iteratedFDeriv ℝ m Uf) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m Uf) 2 μ ≤ bound m := by
    simpa only [s,hInverse0,Uf] using hDisp s t m
  have hUr (m : ℕ) : MemLp (iteratedFDeriv ℝ m Ur) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m Ur) 2 μ ≤ bound m := by
    simpa only [s,hInit,Ur] using hDisp t s m
  have haAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  have hUfTop := embedVec haAbs hR hC hG (hFace (hFaces t).1) hUf
  have hUrTop := embedVec haAbs hR hC hG (hFace (hFaces t).2) hUr
  have hFirst (U : Space → Space) (h : ∀ x, ‖fderiv ℝ U x‖ ≤ Real.exp (C*G)) (x : Space) :
      ‖fderiv ℝ U x‖ ≤ Real.exp (C₁*G*((1:ℝ)+1)^16) := by
    refine (h x).trans (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul_of_nonneg_right hC₀ (zero_le_one.trans hG)).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hG)) (by norm_num)
  have hXF := flow_fullMap_spatialJets_of_weightedDisplacement (hFaces t).1 hχ
    (hFirst _ (fun x => (hLow t x).1)) hUfTop
  have hYF := flow_fullMap_spatialJets_of_weightedDisplacement (hFaces t).2 hχ
    (hFirst _ (fun x => (hLow t x).2)) hUrTop
  have hMap' : μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C₁*G)) • μ := by
    refine (hMap t).trans (Measure.le_iff'.mpr fun w => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hC₀ (zero_le_one.trans hG)))) le_rfl
  have hUp (u : Space → Space) (h : ∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ bound m)
      (m : ℕ) (_ : 0 < m) : MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C₁*G*((m:ℝ)+1)^16) :=
    ⟨(h m).1,(h m).2.trans (widen hC₀ m)⟩
  obtain ⟨hF,hQ,hJac⟩ := flow_shiftedJacobians_spatial_orderEnvelope Φ t (hFaces t).1 (hFaces t).2 μ
    hC₁ hG hMap' hXF (hUp Uf hUf) (hUp Ur hUr)
  have hJ₁ (m : ℕ) : MemLp (iteratedFDeriv ℝ m F) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m F) 2 μ ≤
      Real.exp (C₂*G*((m:ℝ)+1)^16) := (hJac m).1
  have hJ₂ (m : ℕ) : MemLp (iteratedFDeriv ℝ m Q) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m Q) 2 μ ≤
      Real.exp (C₂*G*((m:ℝ)+1)^16) := (hJac m).2
  have hFTop := embedMat haAbs hR hC₂ hG hF hJ₁
  have hQTop := embedMat haAbs hR hC₂ hG hQ hJ₂
  have hCcap : C₁ ≤ S*C := hIncrease.trans hFinish
  refine ⟨hF,hQ,fun m hm x => ⟨(hXF m hm x).trans (widen hCcap m),(hYF m hm x).trans (widen hCcap m)⟩,?_⟩
  intro m U₁ U₂ Fm Qm
  exact ⟨⟨(hUf m).1,(hUf m).2.trans (widen (hC₀.trans hCcap) m),fun x => (hUfTop m x).trans (widen hCcap m)⟩,
    ⟨(hUr m).1,(hUr m).2.trans (widen (hC₀.trans hCcap) m),fun x => (hUrTop m x).trans (widen hCcap m)⟩,
    ⟨(hJ₁ m).1,(hJ₁ m).2.trans (widen hFinish m),fun x => by simpa only [cap,S,C₂,C₁,mul_assoc] using hFTop m x⟩,
    ⟨(hJ₂ m).1,(hJ₂ m).2.trans (widen hFinish m),fun x => by simpa only [cap,S,C₂,C₁,mul_assoc] using hQTop m x⟩⟩

end ChaplyginBlowup.Acoustic
