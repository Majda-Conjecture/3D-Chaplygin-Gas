import ChaplyginBlowup.FiniteAcousticBesselRemainder

/-! Pass the two material Bessel identities to the original background
by spatial truncation. The advection distribution acts on actual L² fields
in conservative form, so no globally temperate coefficient is required. -/

noncomputable section

open Filter MeasureTheory TemperedDistribution ContinuousLinearMap LineDeriv
open scoped ContDiff ENNReal Topology SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
local notation "JBes" => physicalBesselDist

def besselConservativeAdvection {v : Fin 3 → Space → ℂ}
    (hv : BoundedBesselCoefficientWords v) (u : SpatialL2) : Dist :=
  ∑ j : Fin 3, (∂_{axis j} (D (scalarCoefficientL2 (hv j [] (by simp)) u))-
    D (scalarCoefficientL2 (hv j [j] (by simp)) u))

private theorem besselConservativeAdvection_eq {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j)) (u : SpatialL2) :
    besselConservativeAdvection (fun j I hI => (hv j I hI).2) u = advectionDist v (D u) := by
  unfold besselConservativeAdvection
  rw [advectionDist_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [scalarCoefficientL2_toDist (hv j [] (by simp)).1,
    scalarCoefficientL2_toDist (hv j [j] (by simp)).1,
    lineDeriv_smulDist (axis j) (hv j [] (by simp)).1 (hv j [j] (by simp)).1]
  have h₀ : spatialCoefficientJet [] (v j) = v j := rfl
  have h₁ : spatialCoefficientJet [j] (v j) = partialCoeff (axis j) (v j) := rfl
  rw [h₀,h₁,add_sub_cancel_right]

private theorem tendsto_cutoff_advectionDist_from_L2 {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (u : SpatialL2) : Tendsto (fun k => advectionDist (fun j => besselCoefficientCutoff (v j) k) (D u))
      atTop (𝓝 (besselConservativeAdvection (finiteBesselCoefficientWords hv B hB) u)) := by
  let vk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff (v j) k
  let hk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff_boundedSobolev (hv j) k 3
  have hE (k : ℕ) : advectionDist (vk k) (D u) =
      besselConservativeAdvection (fun j I hI => (hk k j I hI).2) u :=
    (besselConservativeAdvection_eq (hk k) u).symm
  change Tendsto (fun k => advectionDist (vk k) (D u)) atTop _
  simp only [hE,besselConservativeAdvection]
  apply tendsto_finsetSum
  intro j _
  have hP (I : List (Fin 3)) (hI : I.length ≤ 3) :=
    ((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp
      (tendsto_besselCoefficientJetCutoff_apply (hv j) I (B j) (fun i hi => hB j i (hi.trans hI)) u)
  exact (((lineDerivOpCLM ℂ Dist (axis j)).continuous.tendsto _).comp (hP [] (by simp))).sub
    (hP [j] (by simp))

private theorem finiteCurl_conservative_flux_comm {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (q : Fin 3 → SpatialL2) (i j : Fin 3)
    (hCurl : ∂_{axis i} (D (q j)) = ∂_{axis j} (D (q i))) :
    let h := finiteBesselCoefficientWords hv B hB
    ∂_{axis i} (D (scalarCoefficientL2 (h j [] (by simp)) (q j))) -
      ∂_{axis j} (D (scalarCoefficientL2 (h j [] (by simp)) (q i))) =
      D (scalarCoefficientL2 (h j [i] (by simp)) (q j)) -
        D (scalarCoefficientL2 (h j [j] (by simp)) (q i)) := by
  intro h
  let kB (k : ℕ) := besselCoefficientCutoff_boundedSobolev (hv j) k 3
  let P (k : ℕ) (I : List (Fin 3)) (hI : I.length ≤ 3) (u : SpatialL2) :=
    D (scalarCoefficientL2 (kB k I hI).2 u)
  have hP (I : List (Fin 3)) (hI : I.length ≤ 3) (u : SpatialL2) :
      Tendsto (fun k => P k I hI u) atTop (𝓝 (D (scalarCoefficientL2 (h j I hI) u))) :=
    ((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp (tendsto_besselCoefficientJetCutoff_apply (hv j) I (B j)
      (fun i hi => hB j i (hi.trans hI)) u)
  have hL := (((lineDerivOpCLM ℂ Dist (axis i)).continuous.tendsto _).comp (hP [] (by simp) (q j))).sub
    (((lineDerivOpCLM ℂ Dist (axis j)).continuous.tendsto _).comp (hP [] (by simp) (q i)))
  have hR := (hP [i] (by simp) (q j)).sub (hP [j] (by simp) (q i))
  have hEq (k : ℕ) : ∂_{axis i} (P k [] (by simp) (q j)) -
      ∂_{axis j} (P k [] (by simp) (q i)) = P k [i] (by simp) (q j)-P k [j] (by simp) (q i) := by
    let a := besselCoefficientCutoff (v j) k
    have hDist (I : List (Fin 3)) (hI : I.length ≤ 3) (u : SpatialL2) :
        P k I hI u = smulLeftCLM ℂ (spatialCoefficientJet I a) (D u) :=
      scalarCoefficientL2_toDist (kB k I hI).1 (kB k I hI).2 u
    rw [hDist [] (by simp) (q j),hDist [] (by simp) (q i),
      hDist [i] (by simp) (q j),hDist [j] (by simp) (q i)]
    change ∂_{axis i} (smulLeftCLM ℂ a (D (q j)))-∂_{axis j} (smulLeftCLM ℂ a (D (q i))) =
      smulLeftCLM ℂ (partialCoeff (axis i) a) (D (q j))-
        smulLeftCLM ℂ (partialCoeff (axis j) a) (D (q i))
    have ha : a.HasTemperateGrowth := (kB k [] (by simp)).1
    have hai : (partialCoeff (axis i) a).HasTemperateGrowth := (kB k [i] (by simp)).1
    have haj : (partialCoeff (axis j) a).HasTemperateGrowth := (kB k [j] (by simp)).1
    rw [lineDeriv_smulDist (axis i) ha hai (D (q j)),
      lineDeriv_smulDist (axis j) ha haj (D (q i)),hCurl]
    abel
  apply tendsto_nhds_unique hL
  exact hR.congr' (Eventually.of_forall fun k => (hEq k).symm)

/-- The actual conservative acoustic fluxes give the material equations
with bounded finite jets. No smoothness assumption on the acoustic fields
beyond their L² representatives and the weak curl identity is used. -/
theorem finiteAcousticMaterialBalances_of_conservativeFlux {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (z y F : SpatialL2) (q K : Fin 3 → SpatialL2)
    (hCurl : ∀ i j, ∂_{axis i} (D (q j)) = ∂_{axis j} (D (q i))) :
    let h := finiteBesselCoefficientWords hv B hB
    let P j := scalarCoefficientL2 (h j [] (by simp))
    let P' i j := scalarCoefficientL2 (h j [i] (by simp))
    let dz := D F + ∑ j, ∂_{axis j} (D (q j)-D (P j z))
    let dq i := D (K i) + ∂_{axis i} (D y-∑ j, D (P j (q j)))
    let r := F-∑ j, P' j j z
    let H i := K i-∑ j, P' i j (q j)
    dz+besselConservativeAdvection h z = (∑ j, ∂_{axis j} (D (q j)))+D r ∧
      (∀ i, dq i+besselConservativeAdvection h (q i) = ∂_{axis i} (D y)+D (H i)) := by
  intro h P P' dz dq r H
  constructor
  · simp only [dz,r,besselConservativeAdvection,map_sub,map_add,map_neg,map_sum,
      sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,P,P']
    abel
  · intro i
    have hFlux (j : Fin 3) := finiteCurl_conservative_flux_comm hv B hB q i j (hCurl i j)
    simp only at hFlux
    have hMove (j : Fin 3) : ∂_{axis i} (D (P j (q j))) =
        ∂_{axis j} (D (P j (q i)))+D (P' i j (q j))-D (P' j j (q i)) := by
      have he := hFlux j
      change ∂_{axis i} (D (P j (q j)))-∂_{axis j} (D (P j (q i))) =
        D (P' i j (q j))-D (P' j j (q i)) at he
      calc
        _ = (∂_{axis i} (D (P j (q j)))-∂_{axis j} (D (P j (q i))))+
              ∂_{axis j} (D (P j (q i))) := by abel
        _ = _ := by rw [he]; abel
    simp only [P,P'] at hMove
    simp only [dq,H,besselConservativeAdvection,map_sub,map_add,map_neg,map_sum,sub_eq_add_neg,lineDerivOp_add,
      lineDerivOp_neg,lineDerivOp_sum,P,P',hMove,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    abel

set_option maxHeartbeats 10000000 in
theorem finiteAcoustic_bessel_gradient_split {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (z r : SpatialL2) (q : Fin 3 → SpatialL2) (dz : Dist) (i : Fin 3)
    (hCurl : ∀ i j, ∂_{axis i} (D (q j)) = ∂_{axis j} (D (q i)))
    (hMass : dz+besselConservativeAdvection (finiteBesselCoefficientWords hv B hB) z =
      (∑ j, ∂_{axis j} (D (q j)))+D r) :
    D (q i) = -(∂_{axis i} (JBes dz)+besselConservativeAdvection (finiteBesselCoefficientWords hv B hB)
      (besselGradientL2 i z)) + D (finiteGradientBesselRemainderL2 (finiteBesselCoefficientWords hv B hB) z r q i) := by
  let vk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff (v j) k
  let hk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff_boundedSobolev (hv j) k 3
  let rhs := (∑ j, ∂_{axis j} (D (q j)))+D r
  let Z (k : ℕ) := rhs-advectionDist (vk k) (D z)
  let Q := besselGradientL2 i z
  let R (k : ℕ) := gradientBesselRemainderL2 (vk k) (hk k) z r q i
  have hZ : Tendsto Z atTop (𝓝 dz) := by
    have he : rhs-besselConservativeAdvection (finiteBesselCoefficientWords hv B hB) z = dz :=
      sub_eq_of_eq_add hMass.symm
    rw [← he]
    exact (tendsto_const_nhds (x := rhs)).sub (tendsto_cutoff_advectionDist_from_L2 hv B hB z)
  have hP := ((lineDerivOpCLM ℂ Dist (axis i)).continuous.tendsto _).comp (((JBes : Dist →L[ℂ] Dist).continuous.tendsto _).comp hZ)
  have hA := tendsto_cutoff_advectionDist_from_L2 hv B hB Q
  have hR := ((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp (tendsto_cutoff_gradientBesselRemainderL2 hv B hB z r q i)
  have hTot := (hP.add hA).neg.add hR
  have hId (k : ℕ) : D (q i) = -(∂_{axis i} (JBes (Z k))+advectionDist (vk k) (D Q)) + D (R k) := by
    have he := weak_acoustic_gradient_bessel_split (v := vk k) (fun j => (hk k j [] (by simp)).1)
      (fun i j => (hk k j [i] (by simp)).1) (D z) (Z k) (D r) (fun j => D (q j))
      (sub_add_cancel rhs _) hCurl i
    dsimp only at he
    rw [show D Q = _ from (physicalBesselGradientDist_of_L2 i z).symm,
      show D (R k) = _ from gradientBesselRemainderL2_toDist (vk k) (hk k) z r q i,
      gradientBesselRemainder]
    exact he.trans (by simp only [Lp.toTemperedDistributionCLM_apply]; abel)
  exact tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := D (q i)))
    (hTot.congr' (Eventually.of_forall fun k => (hId k).symm))

set_option maxHeartbeats 11000000 in
theorem finiteAcoustic_bessel_divergence_split {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (y : SpatialL2) (q H : Fin 3 → SpatialL2) (dq : Fin 3 → Dist)
    (hMomentum : ∀ i, dq i+besselConservativeAdvection (finiteBesselCoefficientWords hv B hB) (q i) =
      ∂_{axis i} (D y)+D (H i)) :
    D y = -(JBes (∑ i, ∂_{axis i} (dq i)) + besselConservativeAdvection
      (finiteBesselCoefficientWords hv B hB) (besselDivergenceL2 q)) +
      D (finiteDivergenceBesselRemainderL2 (finiteBesselCoefficientWords hv B hB) y q H) := by
  let vk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff (v j) k
  let hk (k : ℕ) (j : Fin 3) := besselCoefficientCutoff_boundedSobolev (hv j) k 3
  let rhs (i : Fin 3) := ∂_{axis i} (D y)+D (H i)
  let Z (k : ℕ) (i : Fin 3) := rhs i-advectionDist (vk k) (D (q i))
  let Q := besselDivergenceL2 q
  let R (k : ℕ) := divergenceBesselRemainderL2 (vk k) (hk k) y q H
  have hZ (i : Fin 3) : Tendsto (fun k => Z k i) atTop (𝓝 (dq i)) := by
    have he : rhs i-besselConservativeAdvection (finiteBesselCoefficientWords hv B hB) (q i) = dq i :=
      sub_eq_of_eq_add (hMomentum i).symm
    rw [← he]
    exact (tendsto_const_nhds (x := rhs i)).sub (tendsto_cutoff_advectionDist_from_L2 hv B hB (q i))
  have hSum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    ((lineDerivOpCLM ℂ Dist (axis i)).continuous.tendsto _).comp (hZ i)
  have hP := ((JBes : Dist →L[ℂ] Dist).continuous.tendsto _).comp hSum
  have hA := tendsto_cutoff_advectionDist_from_L2 hv B hB Q
  have hR := ((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp (tendsto_cutoff_divergenceBesselRemainderL2 hv B hB y q H)
  have hTot := (hP.add hA).neg.add hR
  have hId (k : ℕ) : D y = -(JBes (∑ i, ∂_{axis i} (Z k i))+advectionDist (vk k) (D Q)) + D (R k) := by
    have he := weak_acoustic_scalar_bessel_split (v := vk k) (fun j => (hk k j [] (by simp)).1)
      (fun i j => (hk k j [i] (by simp)).1) (D y) (fun i => D (q i)) (Z k) (fun i => D (H i))
      (fun i => sub_add_cancel (rhs i) _)
    dsimp only at he
    rw [show D Q = _ from besselDivergenceL2_as_distribution q,
      show D (R k) = _ from divergenceBesselRemainderL2_toDist (vk k) (hk k) y q H,
      divergenceBesselRemainder]
    exact he.trans (by simp only [Lp.toTemperedDistributionCLM_apply]; abel)
  exact tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := D y))
    (hTot.congr' (Eventually.of_forall fun k => (hId k).symm))

end ChaplyginBlowup.Sobolev
