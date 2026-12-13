import ChaplyginBlowup.BesselCoefficientCutoff

/-! The two explicit Bessel remainders are formed on their physical L²
slices. Their cutoff limits need only three bounded derivatives of v. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Sobolev

abbrev BoundedBesselCoefficientWords (v : Fin 3 → Space → ℂ) :=
  ∀ j (I : List (Fin 3)), I.length ≤ 3 → MemLp (spatialCoefficientJet I (v j)) ⊤ (volume : Measure Space)

def finiteBesselTransportProduct {v : Fin 3 → Space → ℂ}
    (hv : BoundedBesselCoefficientWords v) (I : List (Fin 3)) (hI : I.length ≤ 3)
    (u : Fin 3 → SpatialL2) : SpatialL2 :=
  ∑ j, scalarCoefficientL2 (hv j I hI) (u j)

/-- The remainder in the equation for the acoustic gradient. -/
def finiteGradientBesselRemainderL2 {v : Fin 3 → Space → ℂ}
    (hv : BoundedBesselCoefficientWords v) (z r : SpatialL2) (q : Fin 3 → SpatialL2) (d : Fin 3) : SpatialL2 :=
  let A := finiteBesselTransportProduct hv
  let G := fun j => besselGradientL2 j z
  besselL2 (q d) - A [d] (by simp) G +
    besselGradientL2 d (r - ∑ i : Fin 3,
      ((2:ℂ) • A [i] (by simp) (fun j => besselHessianL2 j i z) +
        A [i,i] (by simp) G))

/-- The remainder in the equation for cσ, with the derivatives moved
past v by the spatial product rule. -/
def finiteDivergenceBesselRemainderL2 {v : Fin 3 → Space → ℂ}
    (hv : BoundedBesselCoefficientWords v) (y : SpatialL2) (q H : Fin 3 → SpatialL2) : SpatialL2 :=
  let A := finiteBesselTransportProduct hv
  let Q₁ k j := besselGradientL2 j (q k)
  let Q₂ i k j := besselHessianL2 j i (q k)
  besselL2 y - (∑ i : Fin 3, ∑ k : Fin 3,
    ((2:ℂ) • (besselGradientL2 k (A [i] (by simp) (Q₂ i k)) -
      besselL2 (A [i,k] (by simp) (Q₂ i k))) +
      (besselGradientL2 k (A [i,i] (by simp) (Q₁ k)) -
        besselL2 (A [i,i,k] (by simp) (Q₁ k))))) -
    (∑ i : Fin 3, ∑ j : Fin 3,
      (besselGradientL2 j (scalarCoefficientL2 (hv j [i] (by simp)) (q i)) -
        besselL2 (scalarCoefficientL2 (hv j [i,j] (by simp)) (q i)))) +
    ∑ i : Fin 3, besselGradientL2 i (H i)

/-- The bounded part of the coefficient hypothesis follows from three
finite Fréchet derivative bounds. -/
theorem finiteBesselCoefficientWords {v : Fin 3 → Space → ℂ} (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i) :
    BoundedBesselCoefficientWords v :=
  fun j I hI => finite_bound_besselCoefficientJet_memLp (hv j) I (B j) (fun i hi => hB j i (hi.trans hI))

private theorem tendsto_cutoff_transportProduct {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (I : List (Fin 3)) (hI : I.length ≤ 3) (u : Fin 3 → SpatialL2) :
    let Vk (k : ℕ) : BoundedBesselCoefficientWords (fun j => besselCoefficientCutoff (v j) k) :=
      fun j J hJ => (besselCoefficientCutoff_boundedSobolev (hv j) k 3 J hJ).2
    Tendsto (fun k => finiteBesselTransportProduct (Vk k) I hI u) atTop
      (𝓝 (finiteBesselTransportProduct (finiteBesselCoefficientWords hv B hB) I hI u)) := by
  intro Vk
  unfold finiteBesselTransportProduct
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_besselCoefficientJetCutoff_apply (hv j) I (B j) (fun i hi => hB j i (hi.trans hI)) (u j)

set_option maxHeartbeats 7800000 in
theorem tendsto_cutoff_gradientBesselRemainderL2 {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (z r : SpatialL2) (q : Fin 3 → SpatialL2) (d : Fin 3) :
    Tendsto (fun k => gradientBesselRemainderL2 (fun j => besselCoefficientCutoff (v j) k)
      (fun j => besselCoefficientCutoff_boundedSobolev (hv j) k 3) z r q d) atTop
      (𝓝 (finiteGradientBesselRemainderL2 (finiteBesselCoefficientWords hv B hB) z r q d)) := by
  let vk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff (v j) k
  let Vk (k : ℕ) : BoundedBesselCoefficientWords (vk k) := fun j J hJ =>
    (besselCoefficientCutoff_boundedSobolev (hv j) k 3 J hJ).2
  let V := finiteBesselCoefficientWords hv B hB
  let A (I : List (Fin 3)) (hI : I.length ≤ 3) := finiteBesselTransportProduct V I hI
  let A' (k : ℕ) (I : List (Fin 3)) (hI : I.length ≤ 3) := finiteBesselTransportProduct (Vk k) I hI
  have hA (I : List (Fin 3)) (hI : I.length ≤ 3) (u : Fin 3 → SpatialL2) :
      Tendsto (fun k => A' k I hI u) atTop (𝓝 (A I hI u)) :=
    tendsto_cutoff_transportProduct hv B hB I hI u
  let G (j : Fin 3) := besselGradientL2 j z
  let K (i j : Fin 3) := besselHessianL2 j i z
  have hS := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    ((hA [i] (by simp) (K i)).const_smul (2:ℂ)).add (hA [i,i] (by simp) G)
  have hR₀ := (tendsto_const_nhds (x := r)).sub hS
  have hR := (besselGradientL2 d).continuous.continuousAt.tendsto.comp hR₀
  exact ((tendsto_const_nhds (x := besselL2 (q d))).sub (hA [d] (by simp) G)).add hR

set_option maxHeartbeats 9800000 in
theorem tendsto_cutoff_divergenceBesselRemainderL2 {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (y : SpatialL2) (q H : Fin 3 → SpatialL2) :
    Tendsto (fun k => divergenceBesselRemainderL2 (fun j => besselCoefficientCutoff (v j) k)
      (fun j => besselCoefficientCutoff_boundedSobolev (hv j) k 3) y q H) atTop
      (𝓝 (finiteDivergenceBesselRemainderL2 (finiteBesselCoefficientWords hv B hB) y q H)) := by
  let vk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff (v j) k
  let Vk (k : ℕ) : BoundedBesselCoefficientWords (vk k) := fun j J hJ =>
    (besselCoefficientCutoff_boundedSobolev (hv j) k 3 J hJ).2
  let V := finiteBesselCoefficientWords hv B hB
  let A (I : List (Fin 3)) (hI : I.length ≤ 3) := finiteBesselTransportProduct V I hI
  let A' (k : ℕ) (I : List (Fin 3)) (hI : I.length ≤ 3) := finiteBesselTransportProduct (Vk k) I hI
  have hA (I : List (Fin 3)) (hI : I.length ≤ 3) (u : Fin 3 → SpatialL2) :
      Tendsto (fun k => A' k I hI u) atTop (𝓝 (A I hI u)) :=
    tendsto_cutoff_transportProduct hv B hB I hI u
  have hP (j : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ 3) (u : SpatialL2) :
      Tendsto (fun k => scalarCoefficientL2 (Vk k j I hI) u) atTop
        (𝓝 (scalarCoefficientL2 (V j I hI) u)) :=
    tendsto_besselCoefficientJetCutoff_apply (hv j) I (B j) (fun i hi => hB j i (hi.trans hI)) u
  let G (k j : Fin 3) := besselGradientL2 j (q k)
  let K (i k j : Fin 3) := besselHessianL2 j i (q k)
  have hS := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
      ((((besselGradientL2 k).continuous.tendsto _).comp (hA [i] (by simp) (K i k))).sub
        ((besselL2.continuous.tendsto _).comp (hA [i,k] (by simp) (K i k)))).const_smul (2:ℂ) |>.add
      ((((besselGradientL2 k).continuous.tendsto _).comp (hA [i,i] (by simp) (G k))).sub
        ((besselL2.continuous.tendsto _).comp (hA [i,i,k] (by simp) (G k))))
  have hBsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
      (((besselGradientL2 j).continuous.tendsto _).comp (hP j [i] (by simp) (q i))).sub
        ((besselL2.continuous.tendsto _).comp (hP j [i,j] (by simp) (q i)))
  let F : SpatialL2 := ∑ i : Fin 3, besselGradientL2 i (H i)
  exact (((tendsto_const_nhds (x := besselL2 y)).sub hS).sub hBsum).add
    (tendsto_const_nhds (x := F))

end ChaplyginBlowup.Sobolev
