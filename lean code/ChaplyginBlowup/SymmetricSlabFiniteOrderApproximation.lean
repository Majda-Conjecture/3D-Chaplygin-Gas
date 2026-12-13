import ChaplyginBlowup.SymmetricSlabApproximation
import ChaplyginBlowup.SymmetricSlabJetEvolution
import ChaplyginBlowup.SymmetricSlabFiniteOrderEnergy
import ChaplyginBlowup.SymmetricSlabGevreyWordNorm

/-! Construct the regularized solutions with one common finite Sobolev
bound. The data and sources have weak derivatives through the chosen
order, and the energy estimate is uniform in the regularization scale. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- The regularized trajectory is chosen before restricting its derivative
equations to the regularity of the forcing. -/
theorem exists_regularised_spatialJet_family {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₀ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T)) (x : L²) :
    ∃ J : ℕ → List Space → ℝ → L²,
      (∀ n l, J n l 0 = spatialMollifierJet n l x) ∧
      (∀ n t l e, IsSpatialWeakDerivative e (J n l t) (J n (e::l) t)) ∧
      ∀ n l t, t ∈ Icc 0 T → HasSpatialWeakDerivativesTo l.length (fun k => F k t) →
        HasDerivAt (J n l) (S.regularised ⊤ n t (J n l t)+spatialMollifier n
          ((∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (J n j t)) l) +
            spatialWeakCommutator (B t) (fun j => spatialMollifier n (J n j t)) l + F l t)) t := by
  have hTop (d : Space) (u : L²) :
      (⊤ : Submodule ℝ L²).starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d ((⊤ : Submodule ℝ L²).starProjection u) := by
    simp only [Submodule.starProjection_top,id_apply]
  obtain ⟨_,u,_,hu₀,_,huD,_⟩ := exists_symmetricSlabApproximation hT S (⊤ : Submodule ℝ L²) hTop
    (F := fun _ => F []) (fun _ => hFc) (norm_nonneg (continuousTimeL2 hFc)) (fun _ => le_rfl) x
  have hInit (n : ℕ) : u n 0 = spatialMollifier n x := by
    simpa only [Submodule.starProjection_top,comp_id] using hu₀ n
  have hDu (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (u n) (S.regularised ⊤ n t (u n t)+spatialMollifier n (F [] t)) t := by
    simpa only [Submodule.starProjection_top,comp_id] using huD n t ht
  choose J _ hJi hJw hJD using fun n => S.exists_regularised_differentiatedSpatialJetTo
    hT n x A B hA₀ hB₀ hA hB F hFc (hInit n) (hDu n)
  exact ⟨J,hJi,fun n t l e => hJw n l e t,hJD⟩

set_option maxHeartbeats 22000000 in
theorem exists_regularised_finiteSpatialJets {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (N : ℕ)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₀ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasSpatialWeakDerivativesTo N (fun l => F l t))
    (x : List Space → L²) (hx : HasSpatialWeakDerivativesTo N x)
    (a : Fin 3 → ℕ → ℝ) (b f : ℕ → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ m, 0 ≤ b m) (hf : ∀ m, 0 ≤ f m)
    (hAn : ∀ t ∈ Icc 0 T, ∀ i m, m ≤ N+1 →
      coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m ≤ a i m)
    (hBn : ∀ t ∈ Icc 0 T, ∀ m, m ≤ N →
      coordinateWordSum (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m ≤ b m)
    (hFn : ∀ t ∈ Icc 0 T, ∀ m, m ≤ N →
      coordinateWordSum (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m ≤ f m) :
    let κ := ∑ i : Fin 3, ∑ m ∈ range (N+1),a i (m+1)
    let B₀ := ∑ m ∈ range (N+1),b m
    let G := ∑ m ∈ range (N+1),f m
    let M := (seedWordPartial 1 N (fun l => x (l.map axis))+G*T)*Real.exp ((S.energyGrowth+B₀)*T)
    let P := Real.exp (-κ*T)
    let R (J : ℕ → List Space → ℝ → L²) (n : ℕ) (t : ℝ) (l : List Space) :=
      (∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (J n j t)) l) +
        spatialWeakCommutator (B t) (fun j => spatialMollifier n (J n j t)) l + F l t
    ∃ J : ℕ → List Space → ℝ → L²,
      (∀ n l,l.length ≤ N → J n l 0 = spatialMollifier n (x l)) ∧
      (∀ n t l e, IsSpatialWeakDerivative e (J n l t) (J n (e::l) t)) ∧
      (∀ n l t,l.length ≤ N → t ∈ Icc 0 T → HasDerivAt (J n l)
        (S.regularised ⊤ n t (J n l t)+spatialMollifier n (R J n t l)) t) ∧
      ∀ n (l : List (Fin 3)) t, l.length ≤ N → t ∈ Icc 0 T →
        ‖J n (l.map axis) t‖ ≤ M/seedGevreyWeight P l.length := by
  intro κ B₀ G M P R
  obtain ⟨J,hJi,hJw,hJD⟩ := S.exists_regularised_spatialJet_family hT A B hA₀ hB₀ hA hB F hFc (x [])
  have hJinit (n : ℕ) (l : List Space) (hl : l.length ≤ N) :
      J n l 0 = spatialMollifier n (x l) :=
    (hJi n l).trans (spatialMollifierJet_eq_of_weakDerivativesTo n N x hx l hl)
  have hD (n : ℕ) (l : List Space) (t : ℝ) (hl : l.length ≤ N) (ht : t ∈ Icc 0 T) :
      HasDerivAt (J n l) (S.regularised ⊤ n t (J n l t)+spatialMollifier n (R J n t l)) t :=
    hJD n l t ht (fun k e hk => hF t ht k e (hk.trans_le hl))
  refine ⟨J,hJinit,hJw,hD,?_⟩
  intro n
  have hInitN : seedWordPartial 1 N (fun k => J n (k.map axis) 0) ≤
      seedWordPartial 1 N (fun k => x (k.map axis)) := by
    apply seedWordPartial_le_of_norm_le_through zero_lt_one N
    intro k hk
    rw [hJinit n (k.map axis) (by simpa only [List.length_map] using hk)]
    exact spatialMollifier_norm_apply_le n _
  intro l t hl ht
  have hInt : (∫ _ in 0..T, G) = G*T := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  have h := S.regularised_spatialJet_terminal_bound N n A B F (J n)
    (fun s _ k e => hJw n s k e) a b (fun _ => G) ha hb continuous_const
    (fun _ _ => Finset.sum_nonneg fun m _ => hf m) hAn hBn
    (fun s hs => Finset.sum_le_sum fun m hm =>
      hFn s hs m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) hInitN (hD n) l t hl ht
  simpa only [hInt,M,P] using h

end ChaplyginBlowup.SymmetricSlabCoefficients
