import ChaplyginBlowup.SeedWeightedTwoDerivativeEmbedding
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The spatial Sobolev step following `eq:flow-time-chain`. Test a
true spatial derivative of arbitrary order on fixed directions. The two
extra spatial derivatives fall on that very same test field. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem ordered_tensor_bound (w : List Space) {f : Space → E} (sf : ContDiff ℝ ∞ f) (x : Space) :
    ‖orderedDerivative w f x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ * (w.map norm).prod := by
  have p : (w.map norm).prod = ∏ i : Fin w.length, ‖w.get i‖ := calc
    _ = ((List.ofFn w.get).map norm).prod := by rw [List.ofFn_get]
    _ = _ := by simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [p]
  have h := (iteratedFDeriv ℝ w.length f x).le_opNorm w.get
  simpa only [iteratedFDeriv_apply_directionWord _ _ sf,List.ofFn_get] using h

/-- The constant is independent of the spatial order, the weight radius
and the field. The hypotheses only use orders m, m+1 and m+2. -/
theorem exists_weighted_spatial_tensor_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R M : ℝ}, 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ M →
    ∀ {f : Space → E}, ContDiff ℝ ∞ f → ∀ m : ℕ,
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    (∀ j ≤ 2, MemLp (iteratedFDeriv ℝ (m+j) f) 2 ν ∧ lpNorm (iteratedFDeriv ℝ (m+j) f) 2 ν ≤ M) →
    ∀ x, conjugatingWeight a R x * ‖iteratedFDeriv ℝ m f x‖ ≤ C*M := by
  obtain ⟨C,hC,embedding⟩ := exists_seed_weighted_sobolev_sup_two (E := E)
  refine ⟨C,hC,?_⟩
  intro a R M ha hu hR hM f sf m ν bounds x
  let χ := conjugatingWeight a R x
  have hw : 0 ≤ χ := (conjugatingWeight_pos a R x).le
  have unit (l : List (Fin 3)) : ((l.map axis).map norm).prod = (1:ℝ) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,ih,mul_one]
      simp [axis,PiLp.norm_single]
  change χ * ‖iteratedFDeriv ℝ m f x‖ ≤ C*M
  rw [← Real.norm_of_nonneg hw,← norm_smul]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC.le hM)
  intro u
  let D := ∏ i : Fin m, ‖u i‖
  have dpos : 0 ≤ D := Finset.prod_nonneg fun _ _ => norm_nonneg _
  let g := orderedDerivative (List.ofFn u) f
  have sg : ContDiff ℝ ∞ g := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ sf.contDiffOn)
  have localBound (l : List (Fin 3)) (hl : l.length ≤ 2) :
      let b := orderedDerivative (l.map axis) g
      MemLp b 2 ν ∧ lpNorm b 2 ν ≤ D*M := by
    intro b
    let w := l.map axis ++ List.ofFn u
    let A := iteratedFDeriv ℝ (m+l.length) f
    have eq : orderedDerivative w f = b := orderedDerivative_append_eq _ _ _
    have sz : w.length = m+l.length := by simp [w,Nat.add_comm]
    have prod : (w.map norm).prod = D := by
      simp only [w,List.map_append,List.prod_append,unit,one_mul,List.map_ofFn,List.prod_ofFn,D,Function.comp_apply]
    have point (y : Space) : ‖b y‖ ≤ D*‖A y‖ := by
      rw [← eq]
      have sameNorm : ‖iteratedFDeriv ℝ w.length f y‖ = ‖A y‖ :=
        congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k f y‖) sz
      calc
        _ ≤ ‖iteratedFDeriv ℝ w.length f y‖*(w.map norm).prod := ordered_tensor_bound w sf y
        _ = D*‖A y‖ := by rw [sameNorm,prod,mul_comm]
    have sm := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (l.map axis) sg.contDiffOn)).continuous
    obtain ⟨mem,cap⟩ := bounds l.length hl
    have dom := mem.norm.const_mul D
    refine ⟨dom.mono' sm.aestronglyMeasurable (Eventually.of_forall point),?_⟩
    have h := lpNorm_mono_real dom point
    change lpNorm b 2 ν ≤ lpNorm (D • fun y => ‖A y‖) 2 ν at h
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg dpos,lpNorm_norm mem.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left cap dpos)
  have pt := embedding ha hu hR (mul_nonneg dpos hM) sg localBound x
  change ‖χ • (iteratedFDeriv ℝ m f x u)‖ ≤ (C*M)*D
  rw [norm_smul,Real.norm_of_nonneg hw,iteratedFDeriv_apply_directionWord m u sf]
  exact pt.trans_eq (by ring)

end ChaplyginBlowup.Seed
