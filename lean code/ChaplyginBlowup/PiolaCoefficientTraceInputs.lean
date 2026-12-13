import ChaplyginBlowup.PiolaLabelNormBounds
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.PiolaCommutatorCoefficientBounds
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The Gram and drift estimates needed by the fixed-coordinate velocity
trace follow from the same mass-scaled flow and drift coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 18000000 in
theorem exists_piolaCoefficient_traceInputs_of_primitive :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ {T : ℝ} {O V : Set SpaceTime}, IsOpen O → IsOpen V →
    (Icc 0 T ×ˢ (univ : Set Space)) ⊆ O →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    ContDiffOn ℝ ∞ X O → ContDiffOn ℝ ∞ v V → ContDiffOn ℝ ∞ ρ V →
    ContDiffOn ℝ ∞ β V → MapsTo (flowLift X) O V → (∀ z ∈ O, 0 < lagrangianMass X ρ z) →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m → ∀ {A₀ A₁ : ℝ}, 0 < A₀ →
    let I := Icc (0:ℝ) T
    let F := velocityJacobian X
    let w := lagrangianMass X ρ
    let M := massScaledFlowJacobian X ρ
    let J := velocityJacobian v ∘ flowLift X
    let L (z : SpaceTime) := J z-(J z).adjoint+β (flowLift X z) • 1
    let H (z : SpaceTime) := piolaKinetic (w z) (F z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (w z) (F z) (J z) (β (flowLift X z))
    let Raw (t : I) (j : ℕ) (A : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) j A ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) j A
    (∀ t, Raw t (b+2) A₀) → (∀ t, Raw t m A₁) →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ m → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T)),
    let DJ (U : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) U
    (∀ l, EqOn (G l) (DJ H l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D l) (DJ R l) (slabInterior T : Set SpaceTime)) →
    let g (t : I) (l : List Space) := orderedDerivative l (fun x => spatialOperatorEntries (H (t,x)-1))
    let N₀ := K*((2:ℝ)^b*A₀+1)^2*A₀
    let N₁ := K*((2:ℝ)^m*A₀+1)^2*A₁
    let B := 1+C*(K*((2:ℝ)^(b+2)*A₀+1)^2*A₀)
    (∀ t (l : List (Fin 3)), l.length ≤ m →
      MemLp (g t (l.map axis)) 2 (volume : Measure Space) ∧ lpNorm (g t (l.map axis)) 2 volume ≤ N₁) ∧
    (∀ t (l : List (Fin 3)), l.length ≤ b → lpNorm (g t (l.map axis)) 2 volume ≤ N₀) ∧
    (∀ l : List (Fin 3), l.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T, ‖G (l.map axis) z‖ ≤ B) ∧
    (∀ l : List (Fin 3), l.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T, ‖D (l.map axis) z‖ ≤ B) ∧
    ‖piolaSlabMultiplierTo m hG []‖ ≤ B ∧ ‖piolaSlabMultiplierTo m hD []‖ ≤ B ∧
    ∃ Dpert : List Space → SpaceTime → Space →L[ℝ] Space,
      ∀ᵐ t ∂timeMeasure T,
        let d (j : List Space) (x : Space) := spatialOperatorEntries (Dpert j (t,x))
        (∀ l ≠ [], ∀ x, Dpert l (t,x) = D l (t,x)) ∧
        (∀ l, ContDiff ℝ ∞ (d l)) ∧
        (∀ l e x, fderiv ℝ (d l) x e = d (e::l) x) ∧
        (∀ l : List Space, l.length ≤ m → MemLp (d l) 2 (volume : Measure Space)) ∧
        (∀ l : List (Fin 3), l.length ≤ b → lpNorm (d (l.map axis)) 2 volume ≤ N₀) ∧
        ∀ l : List (Fin 3), l.length ≤ m → lpNorm (d (l.map axis)) 2 volume ≤ N₁ := by
  obtain ⟨K_G,hK_G,hGram⟩ := exists_piolaGram_wordLp_bound
  obtain ⟨K_R,hK_R,hDrift⟩ := exists_piolaDrift_wordLp_bound
  obtain ⟨C,hC,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ)
  let K := K_G+K_R+1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,C,hK,hC,?_⟩
  intro T O V hO hV hSlab X v ρ β hX hv hρ hβ hMap hw b m hb hbm A₀ A₁ hA₀
    I F w M J L H R Raw hLow hHigh G D hG hD DJ hGform hDform g N₀ N₁ B
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hAdj {a : SpaceTime → Space →L[ℝ] Space} (ha : ContDiffOn ℝ ∞ a O) :
      ContDiffOn ℝ ∞ (fun z => (a z).adjoint) O := adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn ha
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  have hF : ContDiffOn ℝ ∞ F O := velocityJacobian_contDiffOn hO hX
  have hJ : ContDiffOn ℝ ∞ J O := (velocityJacobian_contDiffOn hV hv).comp hLift hMap
  have hL : ContDiffOn ℝ ∞ L O :=
    (hJ.sub (hAdj hJ)).add ((hβ.comp hLift hMap).smul contDiffOn_const)
  have hM : ContDiffOn ℝ ∞ M O := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hInv := (lagrangianMass_contDiffOn hO hX hρ hMap).inv (fun z hz => (hw z hz).ne')
  have hH : ContDiffOn ℝ ∞ H O := hInv.smul ((hAdj hF).mul hF)
  have hR : ContDiffOn ℝ ∞ R O := hInv.smul (hAdj (((hAdj hF).mul hL).mul hF))
  have hInside : (slabInterior T : Set SpaceTime) ⊆ O :=
    fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hSlice {u : SpaceTime → Space →L[ℝ] Space} (hu : ContDiffOn ℝ ∞ u O) (t : I) :
      ContDiff ℝ ∞ (fun x : Space => u (t,x)) :=
    contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  let Cost (n : ℕ) (A : ℝ) := K*((2:ℝ)^n*A₀+1)^2*A
  have hCost_nonneg (n : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ Cost n A := by dsimp only [Cost]; positivity
  have hCoefficients (t : I) {n : ℕ} (hbn : b ≤ n) {A : ℝ} (hA : Raw t n A) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) n (Cost n A) ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) n (Cost n A) := by
    let a (x : Space) := spatialOperatorEntries (M (t,x)-1)
    let d (x : Space) := spatialOperatorEntries (L (t,x))
    have ha : ContDiff ℝ ∞ a := spatialOperatorEntries.contDiff.comp ((hSlice hM t).sub contDiff_const)
    have hd : ContDiff ℝ ∞ d := spatialOperatorEntries.contDiff.comp (hSlice hL t)
    have hw₀ (x : Space) : 0 ≤ w (t,x) := (hw (t,x) (hSlab ⟨t.property,mem_univ x⟩)).le
    have hAt : Raw t b A₀ := ⟨fun l hl => (hLow t).1 l (by omega),
      fun l hl => (hLow t).2 l (by omega)⟩
    have hBoth {j : ℕ} {S : ℝ} (hS : Raw t j S) (l : List (Fin 3)) (hl : l.length ≤ j) :
        let aj := orderedDerivative (l.map axis) a
        let dj := orderedDerivative (l.map axis) d
        MemLp aj 2 (volume : Measure Space) ∧ MemLp dj 2 (volume : Measure Space) ∧
          lpNorm aj 2 volume ≤ S ∧ lpNorm dj 2 volume ≤ S :=
      ⟨(hS.1 l hl).1,(hS.2 l hl).1,(hS.1 l hl).2,(hS.2 l hl).2⟩
    have hApos : 0 ≤ A := lpNorm_nonneg.trans (hA.1 [] (by simp)).2
    let W := (2:ℝ)^n*A₀+1
    have hW : 1 ≤ W := le_add_of_nonneg_left (by positivity)
    have hW₂ : W ≤ W^2 := by nlinarith only [hW,mul_nonneg (sub_nonneg.mpr hW) (zero_le_one.trans hW)]
    have hK₁ : K_G ≤ K := by dsimp only [K]; linarith only [hK_R]
    have hK₂ : K_R ≤ K := by dsimp only [K]; linarith only [hK_G]
    have hG' := hGram (fun x => F (t,x)) (fun x => w (t,x)) hw₀ ha hb hbn hA₀ hAt.1 hA.1
    have hD' := hDrift (fun x => F (t,x)) (fun x => J (t,x)) (fun x => w (t,x))
      (fun x => β (flowLift X (t,x))) hw₀ ha hd hb hbn hA₀ (hBoth hAt) (hBoth hA)
    exact ⟨fun l hl => ⟨(hG' l hl).1,(hG' l hl).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hK₁ hW₂ (zero_le_one.trans hW) hK.le) hApos)⟩,
      fun l hl => ⟨(hD' l hl).1,(hD' l hl).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ (sq_nonneg W)) hApos)⟩⟩
  have hBase (t : I) : Raw t b A₀ := ⟨fun l hl => (hLow t).1 l (by omega),
    fun l hl => (hLow t).2 l (by omega)⟩
  have hC₀ (t : I) := hCoefficients t le_rfl (hBase t)
  have hC₁ (t : I) := hCoefficients t hbm (hHigh t)
  have hC₂ (t : I) := hCoefficients t (show b ≤ b+2 by omega) (hLow t)
  have hTime : ∀ᵐ z ∂labelSlabMeasure T, z ∈ (slabInterior T : Set SpaceTime) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (slabInterior T).isOpen.measurableSet).mpr <|
      (ae_timeInterior T).mono fun t ht => Eventually.of_forall (fun x => ⟨ht,mem_univ x⟩)
  have hBound {U : SpaceTime → Space →L[ℝ] Space} (hU : ContDiffOn ℝ ∞ U O)
      (U₀ : Space →L[ℝ] Space) (hU₀ : ‖U₀‖ ≤ 1)
      (hLp : ∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (U (t,x)-U₀))
        (b+2) (Cost (b+2) A₀))
      (Tj : List Space → SpaceTime → Space →L[ℝ] Space)
      (hTj : ∀ l, EqOn (Tj l) (DJ U l) (slabInterior T : Set SpaceTime))
      (l : List (Fin 3)) (hl : l.length ≤ b) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖Tj (l.map axis) z‖ ≤ B := by
    filter_upwards [hTime] with z hz
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    have hStatic (j : List (Fin 3)) (_ : j.length ≤ b) (x : Space) :
        ‖orderedDerivative (j.map axis) (fun _ : Space => U₀) x‖ ≤ 1 := by
      by_cases hj : j = []
      · simpa only [hj,List.map_nil,orderedDerivative] using hU₀
      · rw [orderedDerivative_const_nonempty U₀ (j.map axis) (fun h => hj (List.map_eq_nil_iff.mp h))]
        simp
    have hAt := hSup (b := b) (N := Cost (b+2) A₀) (S := 1)
      (hCost_nonneg _ hA₀.le) (fun x => U (t,x)) (fun _ => U₀) (hSlice hU t)
      contDiff_const (hLp t) hStatic l hl z.2
    have hSliceEq := orderedDerivativeWithin_spaceSlice isOpen_Ioo.uniqueDiffOn (hU.mono hInside)
      hz.1 (l.map axis) z.2
    rw [orderedDerivativeWithin_eqOn_open (slabInterior T).isOpen (by exact Subset.rfl)
      ((l.map axis).map fun e => ((0,e) : SpaceTime)) U hz] at hSliceEq
    exact (congrArg norm ((hTj _ hz).trans hSliceEq)).le.trans hAt
  have hOne : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simp
  have hGcap := hBound hH 1 hOne (fun t => (hC₂ t).1) G hGform
  have hDcap := hBound hR 0 (by simp) (by simpa only [sub_zero] using fun t => (hC₂ t).2) D hDform
  have hOp {A : List Space → SpaceTime → Space →L[ℝ] Space}
      (hA : ∀ l : List Space, l.length ≤ m → MemLp (A l) ∞ (labelSlabMeasure T))
      (hPoint : ∀ᵐ z ∂labelSlabMeasure T, ‖A [] z‖ ≤ B) :
      ‖piolaSlabMultiplierTo m hA []‖ ≤ B := by
    have hn : ([] : List Space).length ≤ m := Nat.zero_le m
    have hB : 0 ≤ B := add_nonneg zero_le_one (mul_nonneg hC.le (hCost_nonneg _ hA₀.le))
    rw [piolaSlabMultiplierTo,dif_pos hn]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro u
    obtain ⟨u,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier (hA _ hn)).le_of_opNorm_le
      (boundedL2Multiplier_norm_le (hA _ hn) hB hPoint) u
  refine ⟨fun t l hl => (hC₁ t).1 l hl,fun t l hl => ((hC₀ t).1 l hl).2,
    hGcap,hDcap,hOp hG (hGcap [] (by simp)),hOp hD (hDcap [] (by simp)),?_⟩
  have hBudget : ∀ᵐ t ∂timeMeasure T,
      let d (x : Space) := spatialOperatorEntries (R (t,x)-0)
      CoordinateL2Bound d m N₁ ∧
      ∀ l : List (Fin 3), l.length ≤ b → lpNorm (orderedDerivative (l.map axis) d) 2 volume ≤ N₀ := by
    filter_upwards [ae_timeInterior T] with t ht
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    dsimp only
    simp only [sub_zero]
    exact ⟨(hC₁ s).2,fun l hl => ((hC₀ s).2 l hl).2⟩
  exact exists_piolaCoefficientPerturbation_jets 0 (hR.mono hInside) D hDform hBudget

end ChaplyginBlowup.Acoustic
