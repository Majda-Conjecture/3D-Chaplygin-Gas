import ChaplyginBlowup.AcousticBesselFeedbackGain

/-! Products inside the weighted Jacobi regular source in Section 3.
Move any uncompensated derivative to the physical Fourier inverse.
The resulting products only use undifferentiated or Bessel-regularized
input fields, as in the Sobolev-operator treatment of the transport
commutator in OpenAI's Euler/SobolevTransportCommutator.lean. -/

noncomputable section

open TemperedDistribution LineDeriv
open scoped SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "B" => physicalBesselDist

/-- Integrating the advection derivative by parts moves one derivative
onto the Fourier inverse and leaves the exact coefficient derivative. -/
theorem bessel_advection_lineDeriv (d : Space) {a : Fin 3 → Space → ℂ}
    (ha : ∀ j, (a j).HasTemperateGrowth)
    (hd : ∀ j, (partialCoeff d (a j)).HasTemperateGrowth) (u : Dist) :
    B (advectionDist a (∂_{d} u)) =
      ∂_{d} (B (advectionDist a u)) -
        B (advectionDist (fun j => partialCoeff d (a j)) u) := by
  rw [← physicalBesselDist_lineDeriv_comm, lineDeriv_advectionDist d ha hd, map_add]
  abel

/-- The scalar-to-gradient remainder only requires orientation derivatives
of the Bessel field and products before one final Bessel gradient. -/
theorem gradientBesselRemainder_expanded {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (h₁ : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (h₂ : ∀ i j : Fin 3, (partialCoeff (axis i) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (z r : Dist) (q : Fin 3 → Dist) (d : Fin 3) :
    gradientBesselRemainder v z q r d =
      B (q d) - advectionDist (fun j => partialCoeff (axis d) (v j)) (B z) +
        ∂_{axis d} (B (r - ∑ i : Fin 3,
          ((2:ℂ) • advectionDist (fun j => partialCoeff (axis i) (v j)) (∂_{axis i} (B z)) +
            advectionDist (fun j => partialCoeff (axis i) (partialCoeff (axis i) (v j))) (B z)))) := by
  rw [gradientBesselRemainder, advection_physicalBesselDist_commutator hv h₁ h₂,
    map_sub]
  simp only [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg]
  abel

/-- The divergence input to the transport commutator is removed by a
second application of the weak product rule. Each product inside the
outer Bessel operator can now be taken on ordinary spatial L² fields. -/
theorem bessel_advection_divergence_commutator_expanded {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, (v j).HasTemperateGrowth)
    (h₁ : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (h₂ : ∀ i j : Fin 3, (partialCoeff (axis i) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (h₂' : ∀ k i j : Fin 3, (partialCoeff (axis k) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (h₃ : ∀ k i j : Fin 3,
      (partialCoeff (axis k) (partialCoeff (axis i) (partialCoeff (axis i) (v j)))).HasTemperateGrowth)
    (q : Fin 3 → Dist) :
    let Dq := ∑ k : Fin 3, ∂_{axis k} (q k)
    let V₁ (i : Fin 3) := fun j => partialCoeff (axis i) (v j)
    let V₂ (i : Fin 3) := fun j => partialCoeff (axis i) (V₁ i j)
    let a (i k : Fin 3) := advectionDist (V₁ i) (∂_{axis i} (B (q k)))
    let b (i k : Fin 3) := advectionDist (V₂ i) (B (q k))
    let da (i k : Fin 3) := advectionDist (fun j => partialCoeff (axis k) (V₁ i j))
      (∂_{axis i} (B (q k)))
    let db (i k : Fin 3) := advectionDist (fun j => partialCoeff (axis k) (V₂ i j)) (B (q k))
    advectionDist v (B Dq) - B (advectionDist v Dq) =
      -(∑ i : Fin 3, ∑ k : Fin 3,
        ((2:ℂ) • (∂_{axis k} (B (a i k)) - B (da i k)) +
          (∂_{axis k} (B (b i k)) - B (db i k)))) := by
  intro Dq V₁ V₂ a b da db
  have he (i : Fin 3) :
      B (((2:ℂ) • advectionDist (V₁ i) (∂_{axis i} (B Dq))) + advectionDist (V₂ i) (B Dq)) =
        ∑ k : Fin 3, ((2:ℂ) • (∂_{axis k} (B (a i k)) - B (da i k)) +
          (∂_{axis k} (B (b i k)) - B (db i k))) := by
    dsimp only [Dq]
    simp only [map_sum, lineDerivOp_sum]
    simp only [map_add, map_smul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [physicalBesselDist_lineDeriv_comm (axis k), tempered_lineDeriv_comm (axis i) (axis k),
      bessel_advection_lineDeriv (axis k) (h₁ i) (h₂' k i),
      bessel_advection_lineDeriv (axis k) (h₂ i) (h₃ k i)]
  rw [advection_physicalBesselDist_commutator hv h₁ h₂, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => he i

/-- The lower-order divergence source after commuting with ordinary
advection, with no remaining derivative on an L² input before a product. -/
theorem bessel_advection_velocityDerivative_expanded {v : Fin 3 → Space → ℂ}
    (h₁ : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (h₂ : ∀ k i j : Fin 3, (partialCoeff (axis k) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (q : Fin 3 → Dist) :
    B (∑ i : Fin 3, advectionDist (fun j => partialCoeff (axis i) (v j)) (q i)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∂_{axis j} (B (smulLeftCLM ℂ (partialCoeff (axis i) (v j)) (q i))) -
          B (smulLeftCLM ℂ (partialCoeff (axis j) (partialCoeff (axis i) (v j))) (q i))) := by
  simp only [advectionDist_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← physicalBesselDist_lineDeriv_comm, lineDeriv_smulDist _ (h₁ i j) (h₂ j i j), map_add]
  abel

end ChaplyginBlowup.Sobolev
