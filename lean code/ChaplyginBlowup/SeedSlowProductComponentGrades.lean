import ChaplyginBlowup.SeedFastProductComponentGrades

/-! The slow quadratic term in the finite profile source is the sum of the
three coordinate fluxes. Estimate each derivative on its physical component. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem slow_product_as_coordinate_products (U : SoundState) (J : SoundJet) :
    soundSpaceOperator U J = ∑ i : Fin 3, profileFastProduct (axis i) U (J (0,axis i)) := by
  let D (i : Fin 3) := J (0,axis i)
  have hdirs : ∑ i : Fin 3, U.fst i • ((0:ℝ),axis i) = (0,U.fst) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,smul_zero,Finset.sum_const_zero]
    · simpa [axis,Prod.snd_sum,Prod.smul_snd] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr U.fst
  have hj : J (0,U.fst) = ∑ i : Fin 3, U.fst i • D i := by
    rw [← hdirs,map_sum]
    exact sum_congr rfl fun i _ => map_smul J _ _
  have haxis (v : Space) (i : Fin 3) : ⟪axis i,v⟫_ℝ = v i :=
    (real_inner_comm v (axis i)).trans (Newtonian.inner_axis v i)
  apply Prod.ext
  · change (J (0,U.fst)).fst-U.snd • (∑ i : Fin 3, (D i).snd • axis i) = _
    simp only [hj,Prod.fst_sum,Prod.smul_fst,profileFastProduct,soundExchange,Prod.fst_sub,haxis,
      Finset.sum_sub_distrib,Finset.smul_sum,D]
  · change (J (0,U.fst)).snd-U.snd*(∑ i : Fin 3, (D i).fst i) = _
    simp only [hj,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,profileFastProduct,soundExchange,
      Prod.snd_sub,haxis,Finset.sum_sub_distrib,Finset.mul_sum,D]

theorem exists_profileSlowProduct_Mach_grades :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : Space → Space} {s : Space → ℝ} {J : Space → SoundJet}
      {H R μ : ℝ}, 1 ≤ H → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ s →
      (∀ i : Fin 3, ContDiff ℝ ∞ (fun x => J x (0,axis i))) →
      SpatialGevreySup u (H*μ) R → SpatialGevreySup s (H*μ^2) R →
      (∀ i : Fin 3, SpatialGevreyL2 (fun x => (J x (0,axis i)).fst) (H*μ) R ∧
        SpatialGevreyL2 (fun x => (J x (0,axis i)).snd) (H*μ^2) R) →
      let F (x : Space) := soundSpaceOperator (u x,s x) (J x)
      SpatialGevreyL2 (fun x => (F x).fst) (K*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (F x).snd) (K*H^3*μ^3) (2*(2*R)) := by
  obtain ⟨K,hK,fast⟩ := exists_profileFastProduct_Mach_grades
  refine ⟨3*K,by positivity,?_⟩
  intro u s J H R μ hH hR hμ hμ₁ hu hs hJ gu gs jet F
  let D (i : Fin 3) (x : Space) := J x (0,axis i)
  let G (i : Fin 3) (x : Space) := profileFastProduct (axis i) (u x,s x) (D i x)
  have constant (i : Fin 3) : SpatialGevreySup (fun _ : Space => axis i) H R := by
    intro l x
    cases l with
    | nil => simpa [axis,PiLp.norm_single,orderedDerivative] using hH
    | cons j l =>
      rw [Acoustic.orderedDerivative_const_nonempty (axis i) _ (by simp)]
      simp only [Pi.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hH) (pow_nonneg hR _)) (sq_nonneg _)
  have gG (i : Fin 3) := fast (zero_le_one.trans hH) hR hμ hμ₁ contDiff_const hu (hJ i).fst hs
    (hJ i).snd (constant i) gu gs (jet i).1 (jet i).2
  have smooth (i : Fin 3) : ContDiff ℝ ∞ (G i) := by
    have a := (contDiff_const (c := axis i)).inner ℝ hu
    change ContDiff ℝ ∞ (fun x : Space => ⟪axis i,u x⟫_ℝ • D i x -
      s x • ((D i x).snd • axis i,⟪axis i,(D i x).fst⟫_ℝ))
    exact (a.smul (hJ i)).sub (hs.smul (((hJ i).snd.smul contDiff_const).prodMk
      ((contDiff_const (c := axis i)).inner ℝ (hJ i).fst)))
  have he (x : Space) : F x = ∑ i : Fin 3, G i x := slow_product_as_coordinate_products _ _
  simp only [he,Prod.fst_sum,Prod.snd_sum]
  constructor
  · have h := SpatialGevreyL2.finset_sum (Finset.univ : Finset (Fin 3))
      (fun i _ => (smooth i).fst) (fun i _ => (gG i).1)
    simpa [mul_assoc] using h
  · have h := SpatialGevreyL2.finset_sum (Finset.univ : Finset (Fin 3))
      (fun i _ => (smooth i).snd) (fun i _ => (gG i).2)
    simpa [mul_assoc] using h

end ChaplyginBlowup.Seed
