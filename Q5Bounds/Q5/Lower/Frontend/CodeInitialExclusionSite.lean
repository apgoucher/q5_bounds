import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionImages
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPreorder
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLaws

/-! # Install the three descriptions at either rank once -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

namespace Exclusion
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF setF limitStage)
open Force (carry ap pad comp)
open Measure.Pinned (image)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E W R L Y κ l p t η r x C B T U V : Fin n}

open Measure.Pinned (carrierDef orderDef)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem cut {a : HF.Formula n} {e : Nat}
    (h : Pf Γ a e) (sm : depth a ≤ 600) (b : Pf (a::Γ) .bot d) :
    Pf Γ .bot (max e d + 3) := by
  refine (h.cut b).enlarge ?_ (by omega)
  simp only [price,GraphKit.depth,K]
  omega

structure SiteAt (Γ : List (HF.Formula n)) (C B κ : Fin n) : Prop where
  carrier : Pf Γ (binary (setF carrierF) C κ) 0
  order : Pf Γ (binary (setF edgeF) B κ) 0
  limit : Pf Γ (atIndex limitStage κ) 0
  ground : ∃ σ, Force.extend σ orderTheory Γ

theorem SiteAt.pre (s : SiteAt Γ C B κ) (N : Fin n) : Force.Preorder Γ ⟨C,B,N⟩ := by
  obtain ⟨σ,v⟩ := s.ground
  exact preorder v s.carrier s.order s.limit N

theorem SiteAt.map (s : SiteAt Γ C B κ) (i : Force.extend f Γ Δ) :
    SiteAt Δ (f C) (f B) (f κ) := by
  have a := carry i s.carrier
  have b := carry i s.order
  have u := carry i s.limit
  rw [Measure.Pinned.renBinary] at a b
  rw [renIndex] at u
  obtain ⟨σ,v⟩ := s.ground
  exact ⟨a,b,u,_,comp v i⟩

theorem withSite {σ : Fin 7 → Fin n} (paid : Force.extend σ orderTheory Γ)
    (c : Pf Γ (binary (setF carrierF) C κ) 1325)
    (b : Pf Γ (binary (setF edgeF) B κ) 1325)
    (l : Pf Γ (atIndex limitStage κ) (2^242))
    (go : ∀ {Δ}, Force.extend id Γ Δ → SiteAt Δ C B κ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^242) + 9) := by
  let A := binary (setF carrierF) C κ
  let D := binary (setF edgeF) B κ
  let L := atIndex limitStage κ
  have i := Force.addContext Γ A
  have j := Force.addContext (A :: Γ) D
  have r := Force.addContext (D :: A :: Γ) L
  have k : Force.extend id Γ (L :: D :: A :: Γ) := comp (comp i j) r
  have h := go k ⟨get (.tail _ (.tail _ (.head _))),get (.tail _ (.head _)),get (.head _),
    _,comp paid k⟩
  have hl : depth L ≤ 600 := by
    unfold L atIndex
    rw [GraphKit.depth_rename]
    decide +kernel
  have ha : depth A ≤ 600 := (GraphKit.depth_rename ..).le.trans (carrierDef.size.trans (by decide))
  have hb : depth D ≤ 600 := (GraphKit.depth_rename ..).le.trans (orderDef.size.trans (by decide))
  have w := cut (l.weaken (fun _ h => .tail D (.tail A h))) hl h
  have v := cut (b.weaken (fun _ h => .tail A h)) hb w
  exact pad (cut c ha v) (by omega)

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
