import ChaplyginBlowup.FiniteBesselMaterialProduct

/-! The original two-source identity on a physical time slice. It uses
exactly the acoustic variables, fluxes and pressure that define the input
Bessel graphs, and their ordinary L² representatives. -/

noncomputable section

open MeasureTheory Filter TemperedDistribution ContinuousLinearMap LineDeriv
open scoped ContDiff ENNReal SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem besselConservativeAdvection_add {v : Fin 3 → Space → ℂ}
    (h : BoundedBesselCoefficientWords v) (u w : SpatialL2) :
    besselConservativeAdvection h (u+w) =
      besselConservativeAdvection h u + besselConservativeAdvection h w := by
  have hAdd {a : Space → ℂ} (ha : MemLp a ⊤ (volume : Measure Space)) :
      scalarCoefficientL2 ha (u+w) = scalarCoefficientL2 ha u+scalarCoefficientL2 ha w := by
    apply Lp.ext
    filter_upwards [scalarCoefficientL2_ae ha (u+w),scalarCoefficientL2_ae ha u,
      scalarCoefficientL2_ae ha w,Lp.coeFn_add u w,
      Lp.coeFn_add (scalarCoefficientL2 ha u) (scalarCoefficientL2 ha w)]
      with x h₁ h₂ h₃ h₄ h₅
    change (u+w) x = u x+w x at h₄
    change (scalarCoefficientL2 ha u+scalarCoefficientL2 ha w) x =
      scalarCoefficientL2 ha u x+scalarCoefficientL2 ha w x at h₅
    rw [h₁,h₅,h₄,h₂,h₃,mul_add]
  unfold besselConservativeAdvection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hAdd,map_add,lineDerivOp_add]
  abel

private theorem besselConservativeAdvection_sum {v : Fin 3 → Space → ℂ} {ι : Type*}
    (h : BoundedBesselCoefficientWords v) (s : Finset ι) (u : ι → SpatialL2) :
    besselConservativeAdvection h (∑ j ∈ s, u j) = ∑ j ∈ s, besselConservativeAdvection h (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hZero {a : Space → ℂ} (ha : MemLp a ⊤ (volume : Measure Space)) :
        scalarCoefficientL2 ha (0 : SpatialL2) = 0 := by
      apply Lp.ext
      filter_upwards [scalarCoefficientL2_ae ha (0 : SpatialL2),Lp.coeFn_zero ℂ 2 (volume : Measure Space)]
        with x hx h₀
      rw [hx,h₀,Pi.zero_apply,mul_zero]
    simp only [Finset.sum_empty,besselConservativeAdvection,hZero,map_zero,lineDerivOp_zero,sub_self,
      Finset.sum_const_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha,besselConservativeAdvection_add,ih]

set_option maxHeartbeats 16000000 in
theorem finiteJacobi_materialSourceSlice {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (z r y F : SpatialL2) (q H : Fin 3 → SpatialL2) (dz : Dist) (dq : Fin 3 → Dist)
    (hCurl : ∀ i j, ∂_{axis i} (D (q j)) = ∂_{axis j} (D (q i)))
    (Xt : Fin 3 → SpatialL2) (Yt : SpatialL2)
    (hX : ∀ j, D (Xt j) = ∂_{axis j} (physicalBesselDist dz))
    (hY : D Yt = physicalBesselDist (∑ j, ∂_{axis j} (dq j)))
    (C Ct CD : Fin 3 → Space → ℂ) (g gt gD : Space → ℂ)
    (hC : ∀ j, ContDiff ℝ ∞ (C j)) (hg : ContDiff ℝ ∞ g)
    (BC : Fin 3 → ℕ → ℝ) (Bg : ℕ → ℝ)
    (hBC : ∀ j k, k ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ k (C j) x‖ ≤ BC j k)
    (hBg : ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ Bg k)
    (hCD : ∀ j x, CD j x = Ct j x+∑ k, v k x * partialCoeff (axis k) (C j) x)
    (hgD : ∀ x, gD x = gt x+∑ k, v k x * partialCoeff (axis k) g x)
    (hC₀ : ∀ j, MemLp (C j) ⊤ (volume : Measure Space))
    (hC₁ : ∀ j k, MemLp (partialCoeff (axis k) (C j)) ⊤ (volume : Measure Space))
    (hCt : ∀ j, MemLp (Ct j) ⊤ (volume : Measure Space))
    (hCD₀ : ∀ j, MemLp (CD j) ⊤ (volume : Measure Space))
    (hg₀ : MemLp g ⊤ (volume : Measure Space))
    (hg₁ : ∀ k, MemLp (partialCoeff (axis k) g) ⊤ (volume : Measure Space))
    (hgt : MemLp gt ⊤ (volume : Measure Space)) (hgD₀ : MemLp gD ⊤ (volume : Measure Space)) :
    let hV := finiteBesselCoefficientWords hv B hB
    (dz+besselConservativeAdvection hV z = (∑ j, ∂_{axis j} (D (q j)))+D r) →
    (∀ i, dq i+besselConservativeAdvection hV (q i) = ∂_{axis i} (D y)+D (H i)) →
    let X j := besselGradientL2 j z
    let Y := besselDivergenceL2 q
    let Ca j := scalarCoefficientL2 (hC₀ j)
    let Cad j := scalarCoefficientL2 (hCD₀ j)
    let Cat j := scalarCoefficientL2 (hCt j)
    let W := scalarCoefficientL2 hg₀
    let Wt := scalarCoefficientL2 hgt
    let Wd := scalarCoefficientL2 hgD₀
    let R j := finiteGradientBesselRemainderL2 hV z r q j
    let R₀ := finiteDivergenceBesselRemainderL2 hV y q H
    let G₀ := F-(∑ j, (Cad j (X j)+Ca j (R j)))-(Wd Y+W R₀)
    let G₁ := (∑ j, Ca j (X j))+W Y
    let G₁t := (∑ j, (Cat j (X j)+Ca j (Xt j)))+(Wt Y+W Yt)
    let Fphys := F-(∑ j, Ca j (q j))-W y
    D (Fphys-G₀) = D G₁t+besselConservativeAdvection hV G₁ := by
  intro hV hMass hMom X Y Ca Cad Cat W Wt Wd R R₀ G₀ G₁ G₁t Fphys
  have hBound (j k : Fin 3) (u : SpatialL2) :
      ∂_{axis k} (D (besselGradientL2 j u)) = D (besselHessianL2 k j u) := by
    change ∂_{axis k} ((besselGradientL2 j u : SpatialL2) : Dist) =
      ((besselHessianL2 k j u : SpatialL2) : Dist)
    rw [← physicalBesselGradientDist_of_L2,← physicalBesselHessianDist_of_L2]
    exact congrArg (fun U : Dist => ∂_{axis k} U)
      (physicalBesselDist_lineDeriv_comm (axis j) (D u)).symm
  have hSpX (j k : Fin 3) : ∂_{axis k} (D (X j)) = D (besselHessianL2 k j z) := hBound j k z
  have hSpY (k : Fin 3) : ∂_{axis k} (D Y) = D (∑ j, besselHessianL2 k j (q j)) := by
    change ∂_{axis k} (D (∑ j, besselGradientL2 j (q j))) = _
    simp only [map_sum,lineDerivOp_sum,hBound]
  have hSourceX (j : Fin 3) : D (q j) = -(D (Xt j)+besselConservativeAdvection hV (X j))+D (R j) := by
    rw [hX j]
    exact finiteAcoustic_bessel_gradient_split hv B hB z r q dz j hCurl hMass
  have hSourceY : D y = -(D Yt+besselConservativeAdvection hV Y)+D R₀ := by
    rw [hY]
    exact finiteAcoustic_bessel_divergence_split hv B hB y q H dq hMom
  have hB₁ (j : Fin 3) (i : ℕ) (hi : i ≤ 1) := hB j i (hi.trans (by decide))
  have hProdX (j : Fin 3) := finiteBessel_materialProduct hv B hB₁ hV (hC j) (BC j) (hBC j)
    (hCD j) (hC₀ j) (hC₁ j) (hCt j) (hCD₀ j) (X j) (Xt j) (q j) (R j)
    (fun k => besselHessianL2 k j z) (hSpX j) (hSourceX j)
  have hProdY := finiteBessel_materialProduct hv B hB₁ hV hg Bg hBg hgD hg₀ hg₁ hgt hgD₀
    Y Yt y R₀ (fun k => ∑ j, besselHessianL2 k j (q j)) hSpY hSourceY
  have hPX (j : Fin 3) : D (Cat j (X j)+Ca j (Xt j))+besselConservativeAdvection hV (Ca j (X j)) =
      D (Cad j (X j)+Ca j (R j)-Ca j (q j)) := hProdX j
  have hPY : D (Wt Y+W Yt)+besselConservativeAdvection hV (W Y) = D (Wd Y+W R₀-W y) := hProdY
  change D (Fphys-G₀) = D G₁t+besselConservativeAdvection hV G₁
  simp only [Fphys,G₀,G₁t,G₁,besselConservativeAdvection_add,besselConservativeAdvection_sum]
  have hPack : ∑ j : Fin 3, (D (Cat j (X j)+Ca j (Xt j))+besselConservativeAdvection hV (Ca j (X j))) =
      ∑ j : Fin 3, D (Cad j (X j)+Ca j (R j)-Ca j (q j)) :=
    Finset.sum_congr rfl (fun j _ => hPX j)
  simp only [Finset.sum_add_distrib,map_add,map_sub,map_sum,Finset.sum_sub_distrib] at hPack hPY ⊢
  linear_combination (norm := abel) -hPack - hPY

end ChaplyginBlowup.Sobolev
