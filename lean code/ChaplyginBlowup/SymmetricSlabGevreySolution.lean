import ChaplyginBlowup.SymmetricSlabSmoothSource
import ChaplyginBlowup.SymmetricSlabGevreyEnergy

/-! Retain the forced Gevrey estimate on the same actual strong linear
solution as its Friedrichs approximations converge. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 17500000 in
theorem exists_symmetricSlab_gevreySolution {T r κ B₀ : ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀)
    (S : SymmetricSlabCoefficients T K)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₁ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v+A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v+B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (F l t) (F (e::l) t))
    (x : List Space → L²) (hx : ∀ l e, IsSpatialWeakDerivative e (x l) (x (e::l)))
    (a : Fin 3 → ℕ → ℝ) (b f : ℕ → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ m, 0 ≤ b m) (hf : ∀ m, 0 ≤ f m)
    (hAn : ∀ t ∈ Icc 0 T, ∀ i m,
      coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m ≤ a i m)
    (hBn : ∀ t ∈ Icc 0 T, ∀ m,
      coordinateWordSum (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m ≤ b m)
    (hFn : ∀ t ∈ Icc 0 T, ∀ m,
      coordinateWordSum (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m ≤ f m)
    (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    let I := Icc (0:ℝ) T
    let ρ (t : ℝ) := r*Real.exp (-κ*t)
    let W (t : ℝ) (m : ℕ) := seedGevreyWeight (ρ t) m
    (∀ t ∈ I, ∀ N,
      (∑ i : Fin 3, (ρ t)⁻¹*∑ m ∈ range (N+1), W t m*(if m=0 then 0 else
        coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m)) ≤ κ ∧
      (∑ m ∈ range (N+1), W t m*coordinateWordSum
        (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m) ≤ B₀ ∧
      (∑ m ∈ range (N+1), W t m*coordinateWordSum
        (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m) ≤ g t) →
    ∃ V : List (Fin 3) → Trace T L²,
      (∀ l, V l (leftEndpoint hT) = x (l.map axis)) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
      (∀ t : I, HasDerivWithinAt (traceExtension hT (V []))
        ((∑ i, S.principalOperator t i (V [i] t))+S.lower t (V [] t)+F [] t) I t) ∧
      ∀ (t : I) N,
        seedWordPartial (ρ t) N (fun l => V l t) ≤
          (seedWordPartial r N (fun l => x (l.map axis))+(∫ s in 0..(t:ℝ), g s))*
            Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
  intro I ρ W hCoef
  obtain ⟨J,V,hJ₀,hJWeak,hJDiff,hV₀,hVWeak,hVD,X,hRep,hLim⟩ :=
    S.exists_symmetricSlab_smoothSource hT A B hA₀ hB₁ hA hB F hFc hF x hx a b f
      ha hb hf hAn hBn hFn
  refine ⟨V,hV₀,hVWeak,hVD,?_⟩
  intro t N
  let q := seedWordPartial r N (fun l => x (l.map axis))
  have hInit (n : ℕ) : seedWordPartial r N (fun l => J n (l.map axis) 0) ≤ q := by
    apply seedWordPartial_le_of_pointwise_norm_le hr
    intro l
    rw [hJ₀ n]
    exact spatialMollifier_norm_apply_le n _
  have hG (n : ℕ) : seedWordPartial (ρ t) N (fun l => J n (l.map axis) t) ≤
      (q+(∫ s in 0..(t:ℝ), g s))*Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
    have h := S.regularised_spatialJet_gevrey_le hr hκ hB₀ g hg hg₀ N n A B F (J n)
      (fun s _ l e => hJWeak n s l e)
      (fun s hs => hCoef s hs N) (fun l s _ hs => hJDiff n l s hs) t t.property
    have h' : seedWordPartial (ρ t) N (fun l => J n (l.map axis) t) ≤
        (seedWordPartial r N (fun l => J n (l.map axis) 0)+(∫ s in 0..(t:ℝ), g s))*
          Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
      simpa only [seedWordPartial,ρ,W,mul_zero,Real.exp_zero,mul_one] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (add_le_add (hInit n) le_rfl) (Real.exp_nonneg _))
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hJets (l : List (Fin 3)) : Tendsto (fun n => J n (l.map axis) t) atTop (𝓝 (V l t)) := by
    have h := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V l)).comp (hLim l)
    exact h.congr' (Eventually.of_forall fun n => hRep n l t)
  exact le_of_tendsto (seedWordPartial_tendsto (ρ t) N _ _ hJets) (Eventually.of_forall hG)

end ChaplyginBlowup.SymmetricSlabCoefficients
