import ChaplyginBlowup.SymmetricSlabMollifiedJets
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! The exact differentiated equation for one regularized solution.
The derivative order of the principal commutator is controlled by its
nonempty coefficient word, as in the Euler word-energy proof. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private theorem weakDerivative_smoothing (n : ℕ) {e : Space} {u v : L²}
    (h : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialMollifier n u) (spatialMollifier n v) := by
  apply h.map_commuting_translation
  intro d w
  exact (spatialTranslationAverage_translate _ _ _ d w).symm

private theorem weakDerivative_smoothingDerivative (n : ℕ) (a : Space) {e : Space} {u v : L²}
    (h : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialMollifierDerivative n a u) (spatialMollifierDerivative n a v) := by
  apply h.map_commuting_translation
  intro d w
  symm
  exact spatialMollifierDerivative_map_commuting_translation n a
    (translateSpatialL2 (E := K) d).toLinearIsometry.toContinuousLinearMap (fun z w => by
      change translateSpatialL2 d (translateSpatialL2 z w) = translateSpatialL2 z (translateSpatialL2 d w)
      rw [translateSpatialL2_add,translateSpatialL2_add,add_comm d z]) w

omit [CompleteSpace K] in
private theorem weakDerivative_finset_sum {ι : Type*} (s : Finset ι) (e : Space)
    (u v : ι → L²) (h : ∀ i ∈ s, IsSpatialWeakDerivative e (u i) (v i)) :
    IsSpatialWeakDerivative e (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  intro φ
  rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi φ

namespace SymmetricSlabCoefficients

theorem spatialMollifierJet_eq_of_weakDerivativesTo (n m : ℕ) (u : List Space → L²)
    (hu : HasSpatialWeakDerivativesTo m u) (l : List Space) (hl : l.length ≤ m) :
    spatialMollifierJet n l (u []) = spatialMollifier n (u l) := by
  induction l with
  | nil => rw [spatialMollifierJet_nil]
  | cons e l ih =>
    have h := spatialMollifierJet_weakDerivative n l e (u [])
    have hl' : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    rw [ih hl'.le] at h
    exact h.unique ((hu l e hl').spatialTranslationAverage _ _ _)

set_option maxHeartbeats 5600000 in
theorem exists_regularised_differentiatedSpatialJetTo {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (x : L²)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₀ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    {u : ℝ → L²} (h₀ : u 0 = spatialMollifier n x)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F [] t)) t) :
    ∃ J : List Space → ℝ → L², EqOn (J []) u (Icc 0 T) ∧
      (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t)) ∧
      ∀ l t, t ∈ Icc 0 T →
        HasSpatialWeakDerivativesTo l.length (fun k => F k t) → HasDerivAt (J l)
        (S.regularised ⊤ n t (J l t) + spatialMollifier n
          ((∑ i, spatialWeakCommutator (A t i) (fun k => spatialMollifierDerivative n (axis i) (J k t)) l) +
            spatialWeakCommutator (B t) (fun k => spatialMollifier n (J k t)) l + F l t)) t := by
  obtain ⟨J,hJ₀,hJi,hJt,hJw⟩ := S.exists_regularised_spatialJet hT n x hFc h₀ h
  refine ⟨J,hJ₀,hJi,hJw,?_⟩
  intro l t ht hF
  let X (i : Fin 3) (k : List Space) := spatialMollifierDerivative n (axis i) (J k t)
  let Y (k : List Space) := spatialMollifier n (J k t)
  let Z (k : List Space) := (∑ i, spatialWeakOrderedProduct (A t i) (X i) k) +
    spatialWeakOrderedProduct (B t) Y k + F k t
  have hZ₀ : Z [] = (∑ i, S.principalOperator t i (spatialMollifierDerivative n (axis i) (u t))) +
      S.lower t (spatialMollifier n (u t)) + F [] t := by
    simp only [Z,spatialWeakOrderedProduct_nil,hA₀,hB₀,X,Y,hJ₀ ht]
  have hAp (i : Fin 3) (k : List Space) (e : Space) :
      IsSpatialWeakDerivative e (spatialWeakOrderedProduct (A t i) (X i) k)
        (spatialWeakOrderedProduct (A t i) (X i) (e::k)) :=
    spatialWeakOrderedProduct_hasDerivative _ _ _ _ fun j p _ =>
      hA t ht i j e (weakDerivative_smoothingDerivative n (axis i) (hJw p e t))
  have hBp (k : List Space) (e : Space) :
      IsSpatialWeakDerivative e (spatialWeakOrderedProduct (B t) Y k)
        (spatialWeakOrderedProduct (B t) Y (e::k)) :=
    spatialWeakOrderedProduct_hasDerivative _ _ _ _ fun j p _ =>
      hB t ht j e (weakDerivative_smoothing n (hJw p e t))
  have hZ (k : List Space) (e : Space) (hk : k.length < l.length) :
      IsSpatialWeakDerivative e (Z k) (Z (e::k)) :=
    ((weakDerivative_finset_sum Finset.univ e _ _ (fun i _ => hAp i k e)).add (hBp k e)).add (hF k e hk)
  have hEq := spatialMollifierJet_eq_of_weakDerivativesTo n l.length Z hZ l le_rfl
  rw [hZ₀] at hEq
  have hd := hJt l t ht
  rw [hEq] at hd
  have hProduct : Z l = (∑ i, S.principalOperator t i (X i l)) + S.lower t (Y l) +
      ((∑ i, spatialWeakCommutator (A t i) (X i) l) + spatialWeakCommutator (B t) Y l + F l t) := by
    simp only [Z,spatialWeakOrderedProduct_eq,hA₀,hB₀,Finset.sum_add_distrib]
    abel
  rw [hProduct,map_add] at hd
  simpa only [regularised_top_apply,X,Y] using hd

theorem exists_regularised_differentiatedSpatialJet {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (x : L²)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₀ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (F l t) (F (e::l) t))
    {u : ℝ → L²} (h₀ : u 0 = spatialMollifier n x)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F [] t)) t) :
    ∃ J : List Space → ℝ → L², EqOn (J []) u (Icc 0 T) ∧
      (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t)) ∧
      ∀ l t, t ∈ Icc 0 T → HasDerivAt (J l)
        (S.regularised ⊤ n t (J l t) + spatialMollifier n
          ((∑ i, spatialWeakCommutator (A t i) (fun k => spatialMollifierDerivative n (axis i) (J k t)) l) +
            spatialWeakCommutator (B t) (fun k => spatialMollifier n (J k t)) l + F l t)) t := by
  obtain ⟨J,hJ₀,hJi,hJw,hD⟩ := S.exists_regularised_differentiatedSpatialJetTo
    hT n x A B hA₀ hB₀ hA hB F hFc h₀ h
  exact ⟨J,hJ₀,hJi,hJw,fun l t ht => hD l t ht (fun k e _ => hF t ht k e)⟩

end SymmetricSlabCoefficients

end ChaplyginBlowup
