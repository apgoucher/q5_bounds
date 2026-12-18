import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush

/-! # A variable below the extended depth is zero or a shifted old variable -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

open private HistoryAgreement.member HistoryAgreement.casesOf
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementNumbers
open DecoderArithmetic.Commutative (pred decompose casesF)
open Rejection.Trail.Native (casesAt)

theorem indexNumber (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0) :
    Pf Γ (number i) 11000 := by
  let N := number z
  let S := successor z w
  let W := number w
  have v := AddAdvance.isSuccNumber ((G.env.push N).push S)
    (x:=z) (a:=w) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have q := ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra N p)).inlineProof nz
  have h := (G.map (Force.addContext Γ W)).childNumber (i:=w) (get List.mem_cons_self)
    (extra W (pad lt (by decide)))
  exact pad (h.inlineProof q) (by decide)

theorem belowPred (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (st : Pf Γ (successor j i) 0) : Pf Γ (.mem j z) 10000 := by
  obtain ⟨_,g⟩ := G.site.testInputs
  have r := HistoryAgreement.goodCut G.site.eq G.site.region g nz
  have t := HistoryAgreement.member G.site.eq (pad st (by decide))
  have m := ap (HistoryAgreement.casesOf (pad p (by decide)) i).1 lt
  let L := HF.Formula.mem i z
  let R := HF.Formula.eq i z
  let O := orF L R
  have l := HistoryAgreement.descend (extra L (extra O r))
    (b:=i) (get (d:=0) List.mem_cons_self) (extra L (extra O (pad t (by decide))))
  have q := Order.AtRank.mem (k:=Strong.K) (by decide) ((G.site.eq.push O).push R)
    (Order.AtRank.refl (by decide) ((G.site.eq.push O).push R) j) (x:=j) (y:=i) (v:=z)
    (get (p:=R) (d:=0) List.mem_cons_self)
  have b := casesAt (P:=L) (R:=R) (Γ:=O::Γ) (Q:=.mem j z) (d:=9500)
    (get List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (pad l (by decide)) (pad (ap q (extra R (extra O t))) (by decide))
  exact pad (b.inlineProof m) (by decide)

theorem belowCases (A : Base Γ) (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (small : depth P ≤ 2000)
    (zero : Pf (empty i :: Γ) P d)
    (step : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ (number 0) 0 → Pf Δ (successor 0 i.succ) 0 → Pf Δ (.mem 0 z.succ) 0 →
       Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (d+2^222) := by
  let N := number i
  have F := (A.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (indexNumber G nz p lt)
  let R := pred i
  have b : Pf (R::Γ) P (d+11000) := by
    refine pad (takeBoth (Q:=P) (d:=d+10000) (e:=0) (get List.mem_cons_self)
      (of_decide_eq_true rfl) small ?_) (by omega)
    intro Δ f nj st
    have e := Force.comp (Force.addContext Γ R) f
    let B := HF.Formula.mem 0 z.succ
    have lt' := belowPred (G.map e) (MP.numMap e nz) (w:=w.succ) (carry e p)
      (i:=i.succ) (carry e lt) st
    have u := step (Force.comp e (Force.addContext Δ B)) (extra B nj) (extra B st)
      (get List.mem_cons_self)
    exact pad (u.inlineProof lt') (by omega)
  let C := casesF i
  have left : Pf (empty i :: C :: Γ) P d := zero.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have right : Pf (R :: C :: Γ) P (d+11000) := b.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have c := casesAt (P:=empty i) (R:=R) (Γ:=C::Γ) (Q:=P) (d:=d+11000)
    (get List.mem_cons_self) (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega) (pad left (by omega)) right
  exact pad (c.inlineProof cases) (by omega)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
