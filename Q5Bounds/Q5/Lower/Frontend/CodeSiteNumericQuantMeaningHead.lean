import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests

/-! # Satisfaction on an assignment extended by one particular head

The ordered stack can be introduced independently by the decoder and
by the answer table. Extensionality gives the same value on both.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

open Source.Forcing.Decoder (four)
open private Row.Rejection.compareStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

def onHead (U D p σ i : Fin n) : HF.Formula n :=
  .all (.imp (ordered i.succ σ.succ 0) (sat U.succ D.succ p.succ 0))

theorem onHeadMap (f : Fin n → Fin m) :
    rename f (onHead U D p σ i) = onHead (f U) (f D) (f p) (f σ) (f i) := by
  rw [onHead,rename,rename,Order.renameOrdered,satMap]
  rfl

theorem onHeadSize (U D p σ i : Fin n) : depth (onHead U D p σ i) ≤ 200 := by
  rw [onHead,depth,depth,DecoderLookup.orderedDepth,satDepth]
  decide

private theorem satStack (B : Ground Γ U)
    (left : Pf Γ (ordered i σ τ) 0) (right : Pf Γ (ordered i σ t) 0) :
    Pf Γ ((sat U D p τ).imp (sat U D p t)) 10000 := by
  have E := B.env.toEqEnv
  have eq := Row.Rejection.compareStack B.env (pad left (by decide)) right
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) E v)
    (show 2 ≤ 1000 by decide)
  have agree : Order.AtRank.Agree K Γ (four U D p τ) (four U D p t) 1000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l U,l U⟩
    · exact ⟨l D,l D⟩
    · exact ⟨l p,l p⟩
    · exact ⟨pad eq (by decide),pad (Order.AtRank.symm (by decide) E eq) (by decide)⟩
  have h := Order.AtRank.congr E (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ agree (by decide)
  rw [satMap,satMap,satDepth] at h
  exact pad h (by decide)

theorem satOnHead (B : Ground Γ U) (ord : Pf Γ (ordered i σ τ) 0) :
    Bi Γ (sat U D p τ) (onHead U D p σ i) K 11000 := by
  let P := sat U D p τ
  let R := ordered i.succ σ.succ 0
  let Q := onHead U D p σ i
  have h := onHeadSize U D p σ i
  apply Bi.ofProofs
  · let j := Force.comp (Force.addContext Γ P) (Strong.bind (P::Γ) R)
    have o := carry j ord
    rw [Order.renameOrdered] at o
    have b := satStack (D:=D.succ) (p:=p.succ) (t:=0) (B.map j) o
      (get List.mem_cons_self)
    have t := carry (Strong.bind (P::Γ) R) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P at t
    rw [satMap] at t
    exact (ap b t).impI.allI.impI.enlarge
      (by simp only [price,K,depth,R,P,DecoderLookup.orderedDepth,satDepth];decide) (by decide)
  · have t : Pf (Q::Γ) Q 0 := get List.mem_cons_self
    have l := (t.allE τ).enlarge (max_le le_rfl (fit (h.trans (by decide)))) le_rfl
    rw [rename,Order.renameOrdered,satMap] at l
    exact (ap l (extra Q ord)).impI.enlarge
      (by simp only [price,K,depth,Q,satDepth];omega) (by decide)

theorem headMeaning (B : Tag.Supplied Γ G s Λ) (ord : Pf Γ (ordered i σ τ) 0) :
    Meaning Γ (s 2) (s 3) τ η (.var 18) (onHead (s 2) (s 3) (η 18) σ i) (2^233+10) := by
  constructor
  intro m Δ g e b v _
  have l := (Meaning.slot (η:=η) (U:=s 2) (D:=s 3) (σ:=τ) B.basis 18).read e v
    (by rw [satDepth];decide)
  have o := carry e ord
  rw [Order.renameOrdered] at o
  rw [satMap] at l
  rw [onHeadMap]
  exact (Tag.bridge l (satOnHead (B.ground.map e) o) (by rw [satDepth];decide)
    (by rw [satDepth];decide) ((onHeadSize ..).trans (by decide))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
