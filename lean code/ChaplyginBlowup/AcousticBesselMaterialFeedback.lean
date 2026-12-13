import ChaplyginBlowup.AcousticBesselFeedbackGain

/-! The material derivative split of the weighted Jacobi force. The
smoothing operator acts on the original acoustic fields and their
distributional time derivatives. -/

noncomputable section

open TemperedDistribution ContinuousLinearMap LineDeriv
open scoped SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

/-- The conservative acoustic fluxes give the material balances
used by the Bessel splitting, including both derivative-of-velocity terms. -/
theorem weak_acousticMaterialBalances_of_flux {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, (v j).HasTemperateGrowth)
    (hDv : ∀ i j, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (z y B : Dist) (q J : Fin 3 → Dist)
    (hCurl : ∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i)) :
    let dz := B+∑ j, ∂_{axis j} (q j-smulLeftCLM ℂ (v j) z)
    let dq i := J i+∂_{axis i} (y-∑ j, smulLeftCLM ℂ (v j) (q j))
    let r := B-∑ j, smulLeftCLM ℂ (partialCoeff (axis j) (v j)) z
    let H i := J i-∑ j, smulLeftCLM ℂ (partialCoeff (axis i) (v j)) (q j)
    dz+advectionDist v z = (∑ j, ∂_{axis j} (q j))+r ∧
      ∀ i, dq i+advectionDist v (q i) = ∂_{axis i} y+H i := by
  intro dz dq r H
  constructor
  · have hProd (j : Fin 3) :
        ∂_{axis j} (q j-smulLeftCLM ℂ (v j) z) =
          ∂_{axis j} (q j)-
            (smulLeftCLM ℂ (v j) (∂_{axis j} z)+smulLeftCLM ℂ (partialCoeff (axis j) (v j)) z) := by
      simp only [sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,lineDeriv_smulDist _ (hv j) (hDv j j)]
    dsimp only [dz,r]
    simp only [hProd,Finset.sum_sub_distrib,Finset.sum_add_distrib,advectionDist_apply]
    abel
  · intro i
    have hProd :
        (∑ j : Fin 3, ∂_{axis i} (smulLeftCLM ℂ (v j) (q j))) =
          ∑ j : Fin 3, (smulLeftCLM ℂ (v j) (∂_{axis j} (q i))+
            smulLeftCLM ℂ (partialCoeff (axis i) (v j)) (q j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [lineDeriv_smulDist _ (hv j) (hDv i j),hCurl i j]
    dsimp only [dq,H]
    simp only [sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,lineDerivOp_sum,hProd,
      Finset.sum_add_distrib,advectionDist_apply]
    abel

private def transportCoefficient (v : Fin 3 → Space → ℂ) (a : Space → ℂ) : Space → ℂ :=
  fun x => ∑ j, partialCoeff (axis j) a x * v j x

private theorem transportCoefficient_temperate {v : Fin 3 → Space → ℂ} {a : Space → ℂ}
    (hv : ∀ j, (v j).HasTemperateGrowth)
    (ha : ∀ j, (partialCoeff (axis j) a).HasTemperateGrowth) :
    (transportCoefficient v a).HasTemperateGrowth :=
  Function.HasTemperateGrowth.sum fun j _ => (ha j).mul (hv j)

/-- The source paired against the material derivative of the Jacobi test. -/
def weightedJacobiValueSource (C : Fin 3 → Fin 3 → Space → ℂ) (g : Fin 3 → Space → ℂ)
    (z : Dist) (q : Fin 3 → Dist) (i : Fin 3) : Dist :=
  (∑ j, smulLeftCLM ℂ (C i j) (∂_{axis j} (physicalBesselDist z)))+
    smulLeftCLM ℂ (g i) (physicalBesselDist (∑ j, ∂_{axis j} (q j)))

/-- The source paired against the undifferentiated Jacobi test. -/
def weightedJacobiRegularSource (v : Fin 3 → Space → ℂ)
    (C DC : Fin 3 → Fin 3 → Space → ℂ) (g Dg : Fin 3 → Space → ℂ)
    (z r y : Dist) (q F H : Fin 3 → Dist) (i : Fin 3) : Dist :=
  F i-
    (∑ j, (smulLeftCLM ℂ (DC i j) (∂_{axis j} (physicalBesselDist z))+
      smulLeftCLM ℂ (C i j) (gradientBesselRemainder v z q r j)))-
    (smulLeftCLM ℂ (Dg i) (physicalBesselDist (∑ j, ∂_{axis j} (q j)))+
      smulLeftCLM ℂ (g i) (divergenceBesselRemainder v y q H))

private theorem advectionDist_smulDist {v : Fin 3 → Space → ℂ} {a : Space → ℂ}
    (hv : ∀ j, (v j).HasTemperateGrowth) (ha : a.HasTemperateGrowth)
    (hda : ∀ j, (partialCoeff (axis j) a).HasTemperateGrowth) (u : Dist) :
    advectionDist v (smulLeftCLM ℂ a u) =
      smulLeftCLM ℂ a (advectionDist v u)+smulLeftCLM ℂ (transportCoefficient v a) u := by
  have hSum : smulLeftCLM ℂ (transportCoefficient v a) u =
      ∑ j, smulLeftCLM ℂ (partialCoeff (axis j) a * v j) u := by
    have he : transportCoefficient v a =
        (fun x => ∑ j : Fin 3, (partialCoeff (axis j) a * v j) x) := by
      funext x
      simp only [transportCoefficient,Pi.mul_apply]
    have h := smulLeftCLM_sum (F := ℂ) (s := Finset.univ)
      (g := fun j => partialCoeff (axis j) a * v j) (fun j _ => (hda j).mul (hv j))
    rw [he]
    simpa only [sum_apply] using congrArg (fun L : Dist →L[ℂ] Dist => L u) h
  simp only [advectionDist_apply,hSum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lineDeriv_smulDist (axis j) ha (hda j),map_add,
    smulLeftCLM_smulLeftCLM_apply ha (hv j),smulLeftCLM_smulLeftCLM_apply (hda j) (hv j),
    smulLeftCLM_smulLeftCLM_apply (hv j) ha,mul_comm a (v j)]

/-- The time part of a product is written using its two actual slice
derivatives. With the spatial distribution product rule this gives the
material derivative of the product at the same slice. -/
theorem materialDerivative_smulDist {v : Fin 3 → Space → ℂ}
    {a da : Space → ℂ} (hv : ∀ j, (v j).HasTemperateGrowth)
    (ha : a.HasTemperateGrowth) (hda : da.HasTemperateGrowth)
    (hxa : ∀ j, (partialCoeff (axis j) a).HasTemperateGrowth) (u du : Dist) :
    (smulLeftCLM ℂ da u+smulLeftCLM ℂ a du)+advectionDist v (smulLeftCLM ℂ a u) =
      smulLeftCLM ℂ (da+transportCoefficient v a) u+
        smulLeftCLM ℂ a (du+advectionDist v u) := by
  rw [advectionDist_smulDist hv ha hxa,smulLeftCLM_add hda (transportCoefficient_temperate hv hxa)]
  simp only [add_apply,map_add]
  abel

/-- Here C is the matrix Ω minus the conjugation drift times the identity,
and g is the spatial logarithmic gradient of the weight. The terms
named q and y are the actual acoustic gradient and cσ. -/
theorem weightedJacobiForce_material_split
    {v : Fin 3 → Space → ℂ} {C dC : Fin 3 → Fin 3 → Space → ℂ}
    {g dg : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hv' : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (hC : ∀ i j, (C i j).HasTemperateGrowth)
    (hdC : ∀ i j, (dC i j).HasTemperateGrowth)
    (hCx : ∀ i j k : Fin 3, (partialCoeff (axis k) (C i j)).HasTemperateGrowth)
    (hg : ∀ i, (g i).HasTemperateGrowth)
    (hdg : ∀ i, (dg i).HasTemperateGrowth)
    (hgx : ∀ i k : Fin 3, (partialCoeff (axis k) (g i)).HasTemperateGrowth)
    (z dz r y : Dist) (q dq F H : Fin 3 → Dist)
    (hMass : dz+advectionDist v z = (∑ j, ∂_{axis j} (q j))+r)
    (hCurl : ∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i))
    (hMomentum : ∀ i, dq i+advectionDist v (q i) = ∂_{axis i} y+H i) (i : Fin 3) :
    let B := physicalBesselDist
    let X j := ∂_{axis j} (B z)
    let dX j := ∂_{axis j} (B dz)
    let Y := B (∑ j, ∂_{axis j} (q j))
    let dY := B (∑ j, ∂_{axis j} (dq j))
    let G₁ := weightedJacobiValueSource C g z q i
    let dtG₁ := (∑ j, (smulLeftCLM ℂ (dC i j) (X j)+smulLeftCLM ℂ (C i j) (dX j)))+
      (smulLeftCLM ℂ (dg i) Y+smulLeftCLM ℂ (g i) dY)
    let G₀ := weightedJacobiRegularSource v C (fun j k => dC j k+transportCoefficient v (C j k))
      g (fun j => dg j+transportCoefficient v (g j)) z r y q F H i
    F i-(∑ j, smulLeftCLM ℂ (C i j) (q j))-smulLeftCLM ℂ (g i) y =
      G₀+(dtG₁+advectionDist v G₁) := by
  intro B X dX Y dY G₁ dtG₁ G₀
  have hQ (j : Fin 3) : q j = -(dX j+advectionDist v (X j))+gradientBesselRemainder v z q r j := by
    have he := weak_acoustic_gradient_bessel_split hv hv' z dz r q hMass hCurl j
    dsimp only at he
    rw [he,gradientBesselRemainder]
    dsimp only [B,X,dX]
    abel
  have hY : y = -(dY+advectionDist v Y)+divergenceBesselRemainder v y q H := by
    have he := weak_acoustic_scalar_bessel_split hv hv' y q dq H hMomentum
    dsimp only at he
    calc
      _ = _ := he
      _ = _ := by
        dsimp only [B,Y,dY,divergenceBesselRemainder]
        abel
  have hD : dtG₁+advectionDist v G₁ =
      (∑ j, (smulLeftCLM ℂ (dC i j+transportCoefficient v (C i j)) (X j)+
        smulLeftCLM ℂ (C i j) (dX j+advectionDist v (X j))))+
        (smulLeftCLM ℂ (dg i+transportCoefficient v (g i)) Y+
          smulLeftCLM ℂ (g i) (dY+advectionDist v Y)) := by
    dsimp only [dtG₁,G₁,weightedJacobiValueSource]
    rw [map_add,map_sum,add_add_add_comm,← Finset.sum_add_distrib]
    exact congrArg₂ (·+·)
      (Finset.sum_congr rfl fun j _ =>
        materialDerivative_smulDist hv (hC i j) (hdC i j) (hCx i j) (X j) (dX j))
      (materialDerivative_smulDist hv (hg i) (hdg i) (hgx i) Y dY)
  have hI (j : Fin 3) :
      smulLeftCLM ℂ (C i j) (q j) =
        -smulLeftCLM ℂ (C i j) (dX j+advectionDist v (X j))+
          smulLeftCLM ℂ (C i j) (gradientBesselRemainder v z q r j) := by
    rw [hQ j,map_add,map_neg]
  have hZ :
      smulLeftCLM ℂ (g i) y = -smulLeftCLM ℂ (g i) (dY+advectionDist v Y)+
        smulLeftCLM ℂ (g i) (divergenceBesselRemainder v y q H) :=
    calc
      _ = smulLeftCLM ℂ (g i) (-(dY+advectionDist v Y)+divergenceBesselRemainder v y q H) :=
        congrArg (smulLeftCLM ℂ (g i)) hY
      _ = _ := by rw [map_add,map_neg]
  rw [hD,hZ]
  dsimp only [G₀,weightedJacobiRegularSource]
  simp only [hI,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

set_option maxHeartbeats 5600000 in
/-- One Sobolev order of gain for the two specific sources in the
weighted Jacobi material derivative decomposition. -/
theorem weightedJacobiSources_memSobolev (n : ℕ)
    {v : Fin 3 → Space → ℂ} {C DC : Fin 3 → Fin 3 → Space → ℂ}
    {g Dg : Fin 3 → Space → ℂ} {z r y : Dist} {q F H : Fin 3 → Dist}
    (hv : ∀ j, boundedSobolevCoefficient (n+3) (v j))
    (hC : ∀ i j, boundedSobolevCoefficient (n+1) (C i j))
    (hDC : ∀ i j, boundedSobolevCoefficient (n+1) (DC i j))
    (hg : ∀ i, boundedSobolevCoefficient (n+1) (g i))
    (hDg : ∀ i, boundedSobolevCoefficient (n+1) (Dg i))
    (hz : MemSobolev (n:ℝ) 2 z) (hr : MemSobolev (n:ℝ) 2 r)
    (hy : MemSobolev (n:ℝ) 2 y) (hq : ∀ j, MemSobolev (n:ℝ) 2 (q j))
    (hH : ∀ j, MemSobolev (n:ℝ) 2 (H j)) (i : Fin 3) (hF : MemSobolev ((n:ℝ)+1) 2 (F i)) :
    MemSobolev ((n:ℝ)+1) 2 (weightedJacobiValueSource C g z q i) ∧
      MemSobolev ((n:ℝ)+1) 2 (weightedJacobiRegularSource v C DC g Dg z r y q F H i) := by
  have hX (j : Fin 3) : MemSobolev (((n+1:ℕ):ℝ)) 2 (∂_{axis j} (physicalBesselDist z)) := by
    simpa only [Nat.cast_succ] using physicalBesselDist_lineDeriv_memSobolev (d := axis j) hz
  have hY : MemSobolev (((n+1:ℕ):ℝ)) 2 (physicalBesselDist (∑ j, ∂_{axis j} (q j))) := by
    simpa only [Nat.cast_succ] using physicalBesselDist_divergence_memSobolev hq
  have hR (j : Fin 3) : MemSobolev (((n+1:ℕ):ℝ)) 2 (gradientBesselRemainder v z q r j) := by
    simpa only [Nat.cast_succ] using gradientBesselRemainder_memSobolev n hv hz hq hr j
  have hv' (j : Fin 3) : boundedSobolevCoefficient (n+2) (v j) :=
    fun I hI => hv j I (hI.trans (by omega))
  have hS : MemSobolev (((n+1:ℕ):ℝ)) 2 (divergenceBesselRemainder v y q H) := by
    simpa only [Nat.cast_succ] using divergenceBesselRemainder_memSobolev n hv' hy hq hH
  have hG₁ : MemSobolev (((n+1:ℕ):ℝ)) 2 (weightedJacobiValueSource C g z q i) := by
    unfold weightedJacobiValueSource
    apply MemSobolev.add (memSobolev_finset_sum Finset.univ ?_) (memSobolev_smulDist (n+1) (hg i) hY)
    exact fun j _ => memSobolev_smulDist (n+1) (hC i j) (hX j)
  have hG₀ : MemSobolev (((n+1:ℕ):ℝ)) 2 (weightedJacobiRegularSource v C DC g Dg z r y q F H i) := by
    unfold weightedJacobiRegularSource
    have h₁ : MemSobolev (((n+1:ℕ):ℝ)) 2 (F i) := by simpa only [Nat.cast_succ] using hF
    refine (h₁.sub (memSobolev_finset_sum Finset.univ ?_)).sub
      ((memSobolev_smulDist (n+1) (hDg i) hY).add (memSobolev_smulDist (n+1) (hg i) hS))
    exact fun j _ => (memSobolev_smulDist (n+1) (hDC i j) (hX j)).add
      (memSobolev_smulDist (n+1) (hC i j) (hR j))
  simpa only [Nat.cast_succ] using And.intro hG₁ hG₀

end ChaplyginBlowup.Sobolev
