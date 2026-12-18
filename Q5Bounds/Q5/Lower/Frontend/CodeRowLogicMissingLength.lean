import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

/-! # A length for the comparison table

Use the numeral 31 already present at every decoder row. This covers both
kinds of instance addresses and all five kinds of unary addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

def Length (Γ : List (HF.Formula n)) (r l : Fin n) : Prop :=
  ∃ p v t, AddSeed.Pf Γ (number t) 0 ∧ AddSeed.Pf Γ (numeralF t 31) 0 ∧
    AddSeed.Pf Γ (number p) 0 ∧ AddSeed.Pf Γ (number v) 0 ∧
    AddSeed.Pf Γ (pairF r r p) 0 ∧ AddSeed.Pf Γ (pairF r p v) 0 ∧
    AddSeed.Pf Γ (pairF t v l) 0

theorem Length.map (a : Length Γ r l) (i : Force.extend g Γ Δ) :
    Length Δ (g r) (g l) := by
  obtain ⟨p,v,t,nt,lit,np,nv,e₁,e₂,e₃⟩ := a
  have h := DecoderArithmetic.Values.carry i lit
  have u := DecoderArithmetic.Values.carry i e₁
  have w := DecoderArithmetic.Values.carry i e₂
  have y := DecoderArithmetic.Values.carry i e₃
  rw [Line.rename_num] at h
  rw [Line.rename_pair] at u w y
  exact ⟨g p,g v,g t,num i nt,h,num i np,num i nv,u,w,y⟩

private theorem fromLiteral (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (nt : AddSeed.Pf Γ (number x) 0) (lit : AddSeed.Pf Γ (numeralF x 31) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ l, AddSeed.Pf Δ (number l) 0 →
      Length Δ (g r) l → Pf Δ .bot d) :
    Pf Γ .bot (d+9900) := by
  refine join (d:=d+6600) A (AddSeed.pad nr (by decide)) (AddSeed.pad nr (by decide)) ?_
  intro Θ e np ep
  refine join (d:=d+3300) (A.map e) (AddSeed.pad (num e nr) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro Ξ j nv ev
  have a := Force.comp e j
  refine join (d:=d) (A.map a) (AddSeed.pad (num a nt) (by decide))
    (AddSeed.pad nv (by decide)) ?_
  intro Φ k nl el
  have b := Force.comp j k
  have c := Force.comp a k
  have p := DecoderArithmetic.Values.carry b ep
  have v := DecoderArithmetic.Values.carry k ev
  have t := DecoderArithmetic.Values.carry c lit
  rw [Line.rename_pair] at p v
  rw [Line.rename_num] at t
  have t' := num c nt
  have p' := num b np
  exact use c 0 nl ⟨2,1,x.succ.succ.succ,t',t,p',num k nv,p,v,el⟩

theorem withLength {f : Fin 17 → Fin n}
    (e : Force.extend f seeded Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ l, AddSeed.Pf Δ (number l) 0 →
      Length Δ (g r) l → Pf Δ .bot d) :
    Pf Γ .bot (d+11000) := by
  have a := Recognize.numbers (rowOf lookupLaws)
  have z : Pf seeded (number 0) 96 := extra _ a.last
  have t : Pf seeded (numeralF 0 31) 204 := extra _ a.bound
  have h := Strong.carry e z
  have g := Strong.carry e t
  rw [Line.rename_num] at g
  let P := number (f 0)
  let R := numeralF (f 0) 31
  have k := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) R)
  have p : AddSeed.Pf (R :: P :: Γ) P 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have j : AddSeed.Pf (R :: P :: Γ) R 0 := AddSeed.get List.mem_cons_self
  have b : Pf (R :: P :: Γ) .bot (d+9900) := by
    refine fromLiteral (lookupBase.map (Force.comp e k)) (num k nr) p j ?_
    intro m Δ u i l nl len
    exact use (Force.comp k i) l nl len
  exact pad ((b.inlineProof (extra P g)).inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
