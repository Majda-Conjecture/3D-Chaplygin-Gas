import ChaplyginBlowup.PiolaKineticTracePerturbation
import ChaplyginBlowup.PiolaLabelNormBounds
import Mathlib.Topology.Order.OrderClosed

/-! The kinetic trace for the fixed projected equation comes from its
mass-scaled flow matrix. The low operator bound is valid up to the two
time endpoints, with the same margin usable in the slab equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 7000000 in
theorem exists_piolaKinetic_closedSobolev_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {O V : Set SpaceTime}, IsOpen O →
    (Icc 0 T ×ˢ (univ : Set Space)) ⊆ O →
    ∀ {X : SpaceTime → Space} {ρ : SpaceTime → ℝ},
    ContDiffOn ℝ ∞ X O → ContDiffOn ℝ ∞ ρ V → MapsTo (flowLift X) O V →
    (∀ z ∈ O, 0 < lagrangianMass X ρ z) →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m → ∀ {B₀ B₁ : ℝ}, 0 < B₀ →
    let I := Icc (0:ℝ) T
    let A (t : I) (x : Space) := spatialOperatorEntries (massScaledFlowJacobian X ρ (t,x)-1)
    let g (t : I) (l : List Space) := orderedDerivative l
      (fun x => spatialOperatorEntries (piolaKinetic (lagrangianMass X ρ (t,x)) (velocityJacobian X (t,x))-1))
    let HasBound (k : ℕ) (B : ℝ) := ∀ t : I, ∀ l : List (Fin 3), l.length ≤ k →
      MemLp (orderedDerivative (l.map axis) (A t)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (l.map axis) (A t)) 2 volume ≤ B
    HasBound b B₀ → HasBound m B₁ →
    (∀ t (l : List (Fin 3)), l.length ≤ m → MemLp (g t (l.map axis)) 2 (volume : Measure Space)) ∧
    (∀ t (l : List (Fin 3)), l.length ≤ b → lpNorm (g t (l.map axis)) 2 volume ≤ C*((2:ℝ)^b*B₀+1)*B₀) ∧
    (∀ t (l : List (Fin 3)), l.length ≤ m → lpNorm (g t (l.map axis)) 2 volume ≤ C*((2:ℝ)^m*B₀+1)*B₁) := by
  obtain ⟨C,hC,hGram⟩ := exists_piolaGram_wordLp_bound
  refine ⟨C,hC,?_⟩
  intro T O V hO hSlab X ρ hX hρ hMap hw b m hb hbm B₀ B₁ hB₀ I A g HasBound hLow hHigh
  have hA₀ : ContDiffOn ℝ ∞ (fun z => spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)) O :=
    spatialOperatorEntries.contDiff.comp_contDiffOn
      ((massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw).sub contDiffOn_const)
  have hA (t : I) : ContDiff ℝ ∞ (A t) :=
    contDiffOn_univ.mp (hA₀.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  have hMass (t : I) (x : Space) : 0 ≤ lagrangianMass X ρ (t,x) :=
    (hw _ (hSlab ⟨t.property,mem_univ x⟩)).le
  have hAt (t : I) {n : ℕ} (hn : b ≤ n) (Bn : ℝ) :=
    hGram (fun x => velocityJacobian X (t,x)) (fun x => lagrangianMass X ρ (t,x))
      (hMass t) (hA t) hb hn (B₁ := Bn) hB₀ (hLow t)
  exact ⟨fun t l hl => (hAt t hbm B₁ (hHigh t) l hl).1,
    fun t l hl => (hAt t le_rfl B₀ (hLow t) l hl).2,
    fun t l hl => (hAt t hbm B₁ (hHigh t) l hl).2⟩

theorem piolaTrace_margin_of_inverseFlow {P C δ s A : ℝ} (a : ℕ)
    (hP : 2 ≤ P) (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hCP : C ≤ P^a) (hδP : δ⁻¹ ≤ P^a) (hAP : 1+s*A ≤ P^a) :
    let κ := δ/(C^2*(1+s*A)^2)
    0 < κ ∧ κ ≤ (C^2)⁻¹ ∧ κ⁻¹ ≤ P^(5*a) := by
  intro κ
  have hC₂ : 0 < C^2 := pow_pos hC _
  have hJ₁ : 1 ≤ 1+s*A := le_add_of_nonneg_right (mul_nonneg hs hA)
  have hJ₀ : 0 ≤ 1+s*A := zero_le_one.trans hJ₁
  have hCbound : C^2 ≤ C^2*(1+s*A)^2 :=
    le_mul_of_one_le_right hC₂.le (one_le_pow₀ hJ₁)
  have hDenom : 0 < C^2*(1+s*A)^2 := hC₂.trans_le hCbound
  refine ⟨div_pos hδ hDenom,?_,?_⟩
  · calc
      κ ≤ 1/(C^2*(1+s*A)^2) := div_le_div_of_nonneg_right hδ₁ hDenom.le
      _ ≤ 1/C^2 := one_div_le_one_div_of_le hC₂ hCbound
      _ = _ := one_div _
  · have hP₀ : 0 ≤ P := zero_le_two.trans hP
    dsimp only [κ]
    rw [inv_div,div_eq_mul_inv]
    calc
      _ ≤ ((P^a)^2*(P^a)^2)*P^a := mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hC.le hCP _) (pow_le_pow_left₀ hJ₀ hAP _)
          (sq_nonneg _) (by positivity))
        hδP (inv_nonneg.mpr hδ.le) (by positivity)
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact congrArg (fun j : ℕ => P^j) (by omega)

set_option maxHeartbeats 14000000 in
theorem exists_piolaKinetic_traceData_of_coefficients
    {T C κ B Γ₀ Γ₁ : ℝ} (hT : 0 < T) (hC : 0 < C) (hκ : κ ≤ (C^2)⁻¹) (hB : 0 ≤ B)
    {b m : ℕ} (hbm : b ≤ m) {O V : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (f : FlowSpatialFamily T X v) (M : MassSpatialFamily T X v ρ)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, IsUnit (velocityJacobian X (t,x)))
    (hBound : ∀ t ∈ Icc 0 T, ∀ x,
      ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ C)
    (G : List Space → SpaceTime → Space →L[ℝ] Space) :
    let I := Icc (0:ℝ) T
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let J (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) H
    let g (t : I) (l : List Space) :=
      orderedDerivative l (fun x => spatialOperatorEntries (H (t,x)-1))
    (∀ l, l.length ≤ m → EqOn (G l) (J l) (Ioo 0 T ×ˢ (univ : Set Space))) →
    (∀ l, l.length ≤ m → ∃ B' D' : ℝ, 0 ≤ D' ∧
      (∀ z ∈ I ×ˢ (univ : Set Space), ‖J l z‖ ≤ B') ∧
      ∀ z ∈ I ×ˢ (univ : Set Space), ‖directional (1,0) (J l) z‖ ≤ D') →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T, ‖G (l.map axis) z‖ ≤ B) →
    (∀ t (l : List (Fin 3)), l.length ≤ m → MemLp (g t (l.map axis)) 2 (volume : Measure Space)) →
    (∀ t (l : List (Fin 3)), l.length ≤ b → lpNorm (g t (l.map axis)) 2 volume ≤ Γ₀) →
    (∀ t (l : List (Fin 3)), l.length ≤ m → lpNorm (g t (l.map axis)) 2 volume ≤ Γ₁) →
    ∃ (K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2)
      (U : I → List Space → HilbertSpatialL2 SpatialMatrixEntries),
      (∀ l, l.length ≤ m → ContinuousOn (fun t => K t l) I) ∧
      (∀ l, l.length ≤ m → ∀ᵐ t ∂timeMeasure T, ∀ u : SpatialL2,
        ∀ᵐ x ∂volume, K t l u x = G l (t,x) (u x)) ∧
      (∀ t ∈ I, ∀ u ∈ PiolaSolenoidal, κ*‖u‖^2 ≤ ⟪K t [] u,u⟫) ∧
      (∀ t l, ContDiff ℝ ∞ (g t l)) ∧
      (∀ t l i x, fderiv ℝ (g t l) x (axis i) = g t (axis i::l) x) ∧
      (∀ t l, l.length ≤ m → (U t l : Space → SpatialMatrixEntries) =ᵐ[volume] g t l) ∧
      (∀ t l, l.length < m → ∀ e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) ∧
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t
        ∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ∀ u : SpatialL2,
          (K s (l.map axis) u : Space → Space) =ᵐ[volume]
            fun x => spatialMatrixAction (g s (l.map axis) x) (u x)) ∧
      (∀ t (l : List (Fin 3)), l ≠ [] → l.length ≤ b → ‖K t (l.map axis)‖ ≤ B) ∧
      (∀ t j, j ≤ b → spatialWordMaximum (U t) j ≤ Γ₀) ∧
      (∀ t j, j ≤ m → spatialWordMaximum (U t) j ≤ Γ₁) := by
  intro I H J g hG hTime hCap hLp hLow hHigh
  obtain ⟨K₀,hK₀,hRep,hCo⟩ :=
    exists_piolaKinetic_coefficientTraces hT hC m hO hSlab hX hρ hMap hw f M hInv hBound G hG hTime
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hX' := velocityJacobian_contDiffOn hO hX
  have hH : ContDiffOn ℝ ∞ H O :=
    ((lagrangianMass_contDiffOn hO hX hρ hMap).inv (fun z hz => (hw z hz).ne')).smul
      ((adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hX').mul hX')
  have hJ (l : List Space) (hl : l.length ≤ m) :
      ∀ᵐ t ∂timeMeasure T, ∀ u : SpatialL2, ∀ᵐ x ∂volume, K₀ t l u x = J l (t,x) (u x) := by
    filter_upwards [hRep l hl,ae_timeInterior T] with t ht hti
    intro u
    filter_upwards [ht u] with x hx
    rw [hx,hG l hl ⟨hti,mem_univ x⟩]
  obtain ⟨U,hg,hDerivative,hU,hWeak,hNorm,hAct⟩ :=
    exists_piolaKinetic_tracePerturbation hT hO hSlab (X := X) (ρ := ρ) m K₀ hH hJ hLp
  let K (t : ℝ) := K₀ (projIcc 0 T hT.le t)
  have hAt (t : ℝ) (ht : t ∈ I) : K t = K₀ t := by
    dsimp only [K]
    rw [projIcc_of_mem hT.le ht]
  have hTimeRep (l : List Space) (hl : l.length ≤ m) :
      ∀ᵐ t ∂timeMeasure T, ∀ u : SpatialL2, ∀ᵐ x ∂volume, K t l u x = G l (t,x) (u x) := by
    filter_upwards [hRep l hl,ae_timeInterior T] with t ht hti
    simpa only [hAt t (Ioo_subset_Icc_self hti)] using ht
  have hLowOp (l : List (Fin 3)) (hl₀ : l ≠ []) (hl : l.length ≤ b) (t : I) :
      ‖K₀ t (l.map axis)‖ ≤ B := by
    have hlm : (l.map axis).length ≤ m := by simpa only [List.length_map] using hl.trans hbm
    have hAE : ∀ᵐ s ∂timeMeasure T, ‖K₀ s (l.map axis)‖ ≤ B := by
      filter_upwards [hRep (l.map axis) hlm,Measure.ae_ae_of_ae_prod (hCap l hl₀ hl)] with s hKs hCs
      apply (K₀ s (l.map axis)).opNorm_le_bound hB
      intro u
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hKs u,hCs] with x hx hxB
      rw [hx]
      exact (G (l.map axis) (s,x)).le_of_opNorm_le hxB _
    have hMax : (fun s => max ‖K₀ s (l.map axis)‖ B) =ᵐ[(volume : Measure ℝ).restrict I]
        (fun _ => B) := by
      rw [show I = Icc (0:ℝ) T from rfl,← restrict_Ioc_eq_restrict_Icc]
      exact hAE.mono (fun _ hs => max_eq_right hs)
    have hClosed := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hMax
      (continuous_max.comp_continuousOn ((hK₀ (l.map axis) hlm).norm.prodMk continuousOn_const))
      continuousOn_const
    exact (le_max_left _ _).trans_eq (hClosed t.property)
  have hWord (t : I) {j : ℕ} (hj : j ≤ m) {D : ℝ}
      (hD : ∀ l : List (Fin 3), l.length = j → lpNorm (g t (l.map axis)) 2 volume ≤ D) :
      spatialWordMaximum (U t) j ≤ D := by
    apply Finset.sup'_le
    intro w _
    let l := List.ofFn w
    have hl : l.length = j := List.length_ofFn
    change ‖U t (l.map axis)‖ ≤ D
    rw [hNorm t l (hl.le.trans hj)]
    exact hD l hl
  refine ⟨K,U,?_,hTimeRep,?_,hg,hDerivative,hU,hWeak,?_,?_,?_,?_⟩
  · intro l hl
    exact ((continuousOn_iff_continuous_domRestrict.mp (hK₀ l hl)).comp continuous_projIcc).continuousOn
  · intro t ht u hu
    rw [hAt t ht]
    exact (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans (hCo t ht u hu)
  · filter_upwards [hAct] with t ht
    intro s l hNonempty hl u
    rw [hAt (s:ℝ) s.property]
    exact ht l hNonempty hl u
  · intro t l hl₀ hl
    exact hLowOp l hl₀ hl (projIcc 0 T hT.le t)
  · exact fun t j hj => hWord t (hj.trans hbm) (fun l hl => hLow t l (hl.le.trans hj))
  · exact fun t j hj => hWord t hj (fun l hl => hHigh t l (hl.le.trans hj))

end ChaplyginBlowup.Acoustic
