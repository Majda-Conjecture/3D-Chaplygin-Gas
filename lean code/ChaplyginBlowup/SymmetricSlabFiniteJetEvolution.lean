import ChaplyginBlowup.FiniteOrderedJetProduct
import ChaplyginBlowup.SymmetricSlabMollifiedJets
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! The differentiated Friedrichs equation with finite spatial coefficient
words and a lower term which acts on the finite Sobolev field. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private theorem mollifierJet_eq_of_finiteWeakDerivatives (n N : ℕ)
    (Z : ∀ l : List Space, l.length ≤ N → L²)
    (hZ : ∀ (l : List Space) (hl : l.length < N) (e : Space), IsSpatialWeakDerivative e
      (Z l hl.le) (Z (e::l) (Nat.succ_le_of_lt hl)))
    (l : List Space) (hl : l.length ≤ N) :
    spatialMollifierJet n l (Z [] (Nat.zero_le N)) = spatialMollifier n (Z l hl) := by
  induction l with
  | nil => rw [spatialMollifierJet_nil]
  | cons e l ih =>
    have hl' : l.length < N := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have h := spatialMollifierJet_weakDerivative n l e (Z [] (Nat.zero_le N))
    rw [ih hl'.le] at h
    exact h.unique ((hZ l hl' e).spatialTranslationAverage _ _ _)

private theorem finiteJet_derivative_mollifierGradient (n : ℕ) (a : Space) {e : Space} {u v : L²}
    (h : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialMollifierDerivative n a u) (spatialMollifierDerivative n a v) := by
  apply h.map_commuting_translation
  intro d w
  symm
  exact spatialMollifierDerivative_map_commuting_translation n a
    (translateSpatialL2 (E := K) d).toLinearIsometry.toContinuousLinearMap (fun z w => by
      change translateSpatialL2 d (translateSpatialL2 z w) = translateSpatialL2 z (translateSpatialL2 d w)
      rw [translateSpatialL2_add,translateSpatialL2_add,add_comm d z]) w

set_option maxHeartbeats 7000000 in
/-- Differentiate the same regularized trajectory using only principal
words through `N`. The lower term is applied to the actual mollified field
with its weak derivatives, as a Sobolev action. -/
theorem exists_regularised_finiteJetEvolution {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (n N : ℕ) (x : L²)
    (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] (Nat.zero_le N) = S.principalOperator t i)
    (hA : ∀ t i (l : List Space) (hl : l.length < N) e {w z : L²},
      IsSpatialWeakDerivative e w z →
      IsSpatialWeakDerivative e (A t i l hl.le w)
        (A t i l hl.le z + A t i (e::l) (Nat.succ_le_of_lt hl) w))
    (hLower : ∀ (t : Icc (0:ℝ) T) (Y : List Space → L²), HasSpatialWeakDerivativesTo N Y →
      ∃ V : List Space → L², HasSpatialWeakDerivativesTo N V ∧ V [] = S.lower t (Y []))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasSpatialWeakDerivativesTo N (fun l => F l t))
    {u : ℝ → L²} (h₀ : u 0 = spatialMollifier n x)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F [] t)) t) :
    ∃ J : List Space → ℝ → L², EqOn (J []) u (Icc 0 T) ∧
      (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t)) ∧
      ∀ (t : Icc (0:ℝ) T),
        ∃ V : List Space → L², HasSpatialWeakDerivativesTo N V ∧
          V [] = S.lower t (spatialMollifier n (J [] t)) ∧
          ∀ (l : List Space) (hl : l.length ≤ N), HasDerivAt (J l)
            (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
              (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t := by
  obtain ⟨J,hJ₀,hJi,hJt,hJw⟩ := S.exists_regularised_spatialJet hT n x hFc h₀ hu
  refine ⟨J,hJ₀,hJi,hJw,?_⟩
  intro t
  let X (i : Fin 3) (l : List Space) := spatialMollifierDerivative n (axis i) (J l t)
  let Y (l : List Space) := spatialMollifier n (J l t)
  have hY : HasSpatialWeakDerivativesTo N Y := by
    intro l e _
    apply (hJw l e t).map_commuting_translation
    intro d w
    exact (spatialTranslationAverage_translate _ _ _ d w).symm
  obtain ⟨V,hV,hV₀⟩ := hLower t Y hY
  refine ⟨V,hV,hV₀,?_⟩
  let Z (l : List Space) (hl : l.length ≤ N) :=
    (∑ i, finiteOrderedJetProduct (A t i) (X i) l hl) + V l + F l t
  have hZ₀ : Z [] (Nat.zero_le N) =
      (∑ i, S.principalOperator t i (spatialMollifierDerivative n (axis i) (u t))) +
      S.lower t (spatialMollifier n (u t)) + F [] t := by
    simp only [Z,finiteOrderedJetProduct_nil,hA₀,hV₀,X,Y,hJ₀ t.property]
  have hZ (l : List Space) (hl : l.length < N) (e : Space) :
      IsSpatialWeakDerivative e (Z l hl.le) (Z (e::l) (Nat.succ_le_of_lt hl)) := by
    have hAp (i : Fin 3) := finiteOrderedJetProduct_weakDerivative (A t i) (X i) l hl e
      (fun k hk _ _ => hA t i k hk e)
      (fun k _ => finiteJet_derivative_mollifierGradient n (axis i) (hJw k e t))
    have hSum : IsSpatialWeakDerivative e
        (∑ i, finiteOrderedJetProduct (A t i) (X i) l hl.le)
        (∑ i, finiteOrderedJetProduct (A t i) (X i) (e::l) (Nat.succ_le_of_lt hl)) := by
      intro φ
      rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hAp i φ
    exact (hSum.add (hV l e hl)).add (hF t t.property l e hl)
  intro l hl
  have hEq := mollifierJet_eq_of_finiteWeakDerivatives n N Z hZ l hl
  rw [hZ₀] at hEq
  have hd := hJt l t t.property
  rw [hEq] at hd
  exact hd

/-- The unchanged symmetric principal operator acts on the top jet. The
remainder contains the finite principal commutator and the lower Leibniz
remainder on the very same field. -/
theorem regularised_finiteJet_derivative {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (n N : ℕ) (t : Icc (0:ℝ) T)
    (A : Fin 3 → ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (hA₀ : ∀ i, A i [] (Nat.zero_le N) = S.principalOperator t i)
    (J F : List Space → ℝ → L²) (V : List Space → L²) (l : List Space) (hl : l.length ≤ N)
    (hD : HasDerivAt (J l) (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A i)
      (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t) :
    HasDerivAt (J l) (S.regularised ⊤ n t (J l t) + spatialMollifier n
      ((∑ i, finiteOrderedJetCommutator (A i)
        (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) +
        (V l - S.lower t (spatialMollifier n (J l t))) + F l t)) t := by
  simp only [regularised_top_apply,← map_add]
  convert hD using 2
  simp only [finiteOrderedJetProduct_eq_principal_add_commutator,hA₀,Finset.sum_add_distrib]
  abel

end ChaplyginBlowup.SymmetricSlabCoefficients
