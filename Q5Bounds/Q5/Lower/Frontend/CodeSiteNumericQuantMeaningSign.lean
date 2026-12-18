import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningDomain

/-! # Extracting the signed instance of a bounded quantifier

For equal quantifier and truth bits, specialise at an arbitrary number.
For opposite bits, introduce a fresh number inside a refutation. The
latter rule covers the negation of a universal without a choice function.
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

local notation "sign" => Row.Propositional.signed
open GuardRewrite (neg)

theorem withQuantHead (value : Bool)
    (src : Pf Γ (sign value (quantified (!value) U D p σ)) d)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i, Pf Δ (.mem i (f U)) 0 → Pf Δ (number i) 0 →
        Pf Δ (sign value (onHead (f U) (f D) (f p) (f σ) i)) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+200) := by
  let L := HF.Formula.mem 0 U.succ
  let N := number (0 : Fin (n+1))
  let R := onHead U.succ D.succ p.succ σ.succ 0
  let T := L :: Γ.map (rename Fin.succ)
  have h : depth R ≤ 200 := onHeadSize ..
  have j := Strong.bind Γ L
  cases value
  · have k := Force.comp j (Force.comp (Force.addContext T N)
      (Force.addContext (N::T) (R.imp .bot)))
    have no := next k 0 (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have t : Pf Γ (quantified true U D p σ) (e+20) :=
      no.impI.classical.impI.impI.allI.enlarge
        (by simp only [price,K,depth,N,L,DecoderLookup.numberDepth];omega) (by omega)
    exact pad (ap src t) (by omega)
  · let H := andF N R
    have k := Force.comp j (Force.comp (Force.addContext T H)
      (Force.comp (Force.addContext _ N) (Force.addContext _ R)))
    have no := next k 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have a : Pf (H::T) H 0 := get List.mem_cons_self
    have sm : price H ≤ K := by
      simp only [price,K,H,N,depth_and,DecoderLookup.numberDepth];omega
    have y := (no.inlineProof (extra N (a.right sm))).inlineProof (a.left sm)
    have t : Pf Γ (each U (neg H)) (e+100) :=
      y.impI.impI.allI.enlarge
        (by simp only [price,K,depth,L,H,N,depth_and,DecoderLookup.numberDepth];omega) (by omega)
    exact pad (ap src t) (by omega)

theorem quantHeadAt (value : Bool)
    (src : Pf Γ (sign value (quantified value U D p σ)) d)
    (li : Pf Γ (.mem i U) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (sign value (onHead U D p σ i)) (d+100) := by
  let P := onHead U.succ D.succ p.succ σ.succ 0
  let R := onHead U D p σ i
  have h : depth P ≤ 200 := onHeadSize ..
  have u : depth R ≤ 200 := onHeadSize ..
  cases value
  · let H := andF (number 0) P
    have sm : price (each U (neg H)) ≤ K := by
      simp only [price,K,depth,H,each,neg,depth_and,DecoderLookup.numberDepth];omega
    have t : Pf Γ (each U (neg H)) (d+8) :=
      src.classical.enlarge (max_le le_rfl sm) (by omega)
    have app := (t.allE i).enlarge (max_le le_rfl sm) le_rfl
    unfold neg H P at app
    rw [rename,rename,rename,Line.rename_and,Line.rename_number,onHeadMap] at app
    have no : Pf Γ ((andF (number i) R).imp .bot) (d+11) := ap app li
    have witness : Pf (R::Γ) (andF (number i) R) 24 :=
      (extra R ni).andI (get List.mem_cons_self)
        (by simp only [price,K,depth_and,DecoderLookup.numberDepth];omega)
    exact (ap (extra R no) witness).impI.enlarge
      (by simp only [price,K,depth];omega) (by omega)
  · have t : Pf Γ (each U ((number 0).imp P)) d := src
    have app := (t.allE i).enlarge (max_le le_rfl
      (fit ((quantifiedSize true U D p σ).trans (by decide)))) le_rfl
    unfold P at app
    rw [rename,rename,rename,Line.rename_number,onHeadMap] at app
    exact pad (ap (ap app li) ni) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
