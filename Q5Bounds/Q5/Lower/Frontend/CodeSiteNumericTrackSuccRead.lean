import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTruth

/-! # Instantiating a child at the actual shift and demanded slot -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

private theorem atEach {P : HF.Formula (n+1)} (h : Pf Γ (each U P) d)
    (s : depth (each U P) ≤ 1000) (live : Pf Γ (.mem x U) 1000) :
    Pf Γ (rename (Fin.cases x id) P) (d+1003) ∧ depth (rename (Fin.cases x id) P) ≤ 1000 := by
  have t := (h.allE x).enlarge (max_le le_rfl (Strong.fit (s.trans (by decide)))) le_rfl
  exact ⟨pad (ap t live) (by omega),by rw [depth_rename]; rw [eachDepth] at s; omega⟩

theorem useEmission (B : Tag.Supplied Γ G s Λ)
    (h₀ : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0) (nh : Pf Γ (number h) 0)
    (pr : Pf Γ (pairF r z h) 0) (entry : Pf Γ (entryF 0 H h x p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) d) :
    Bi Γ (sat (s 2) (s 3) p τ) (variableValue (s 2) (s 4) τ z u) K (d+6000) := by
  have sm := emissionSize H (s 2) (s 4) (s 3) σ N w x u
  have r₁ := atEach h₀ (sm.trans (by decide)) (pad lt (by decide))
  have lr := Least.liveNum B.ground nr
  have lz := Least.liveNum B.ground nz
  have lp := Least.liveNum B.ground np
  have lh := Least.liveNum B.ground nh
  have h' : Pf Γ (graphCase H (s 2) (s 4) (s 3) σ N w x u τ r z p h) 5015 := by
    have r₂ := atEach r₁.1 r₁.2 (pad lr (by decide))
    have r₃ := atEach r₂.1 r₂.2 (pad lz (by decide))
    have r₄ := atEach r₃.1 r₃.2 (pad lp (by decide))
    have r₅ := (atEach r₄.1 r₄.2 (pad lh (by decide))).1
    simp only [graphCaseMap] at r₅
    exact r₅
  have t := ap (ap (ap (ap (ap (ap (ap h' nr) nz) np) nh) pr) entry) tr
  exact (Tag.toBi (p:=sat (s 2) (s 3) p τ) (q:=variableValue (s 2) (s 4) τ z u) t
    (by rw [satDepth];decide) (by rw [valueSize];decide)).pad (by omega)

theorem eqValue (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (value : Pf Γ (variableValue (s 2) (s 4) τ z y) 3200) :
    Bi Γ (.eq y v) (variableValue (s 2) (s 4) τ z v) K (2^232) := by
  let L := HF.Formula.eq y v
  let R := variableValue (s 2) (s 4) τ z v
  have sm : depth R = 158 := valueSize ..
  apply Bi.ofProofs
  · have A := B.basis.map (Force.addContext Γ L)
    have h := valueCongr (k:=z) (y:=z) (u:=v) A
      (pad (Order.AtRank.refl (by decide) A.eq z) (by decide))
      (get List.mem_cons_self) (extra L value)
    exact h.impI.enlarge (max_le le_rfl (Strong.fit (by
      change depth (L.imp R) ≤ _;rw [depth,sm,depth];decide))) (by decide)
  · let C := B.map (Force.addContext Γ R)
    have F : Env (R::Γ) (s 2) (s 4) τ :=
      ⟨C.basis,C.ground,pad C.terms (by decide),pad (extra R live) (by decide)⟩
    have h := uniqueValue (v:=v) F (extra R value) (get List.mem_cons_self)
    exact h.impI.enlarge (max_le le_rfl (Strong.fit (by
      change depth (R.imp L) ≤ _;rw [depth,sm,depth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
