import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWidth

/-! # Opening a child and deriving the child's numerical window -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

open Prepared.Tag.Scheme (mapped)

theorem Frame.child (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    {rest : HF.Formula (n+1)}
    (src : Pf Γ (ex (andF (entryF k W.succ x.succ a.succ 0) rest)) e)
    (small : depth rest ≤ 500)
    (body : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ (entryF k W.succ x.succ a.succ 0) 0 → Pf Θ rest 0 →
      Small Θ L.succ 0 (2^227) → AddSeed.Pf Θ (number 0) 0 →
      Fits Θ (t.view (Fin.succ ∘ f) p) d) :
    Fits Γ (t.view f p) (e+d+2^228) := by
  intro size
  let R := entryF k W.succ x.succ a.succ 0
  let D := andF R rest
  let E := D :: Γ.map (rename Fin.succ)
  let Θ := rest :: R :: E
  let N := number (0 : Fin (n+1))
  have h : Pf E D 0 := get List.mem_cons_self
  have s : depth (ex D) ≤ 4000 := by
    have r := entrySize hk W.succ x.succ a.succ 0
    rw [depth_ex,show D = andF R rest from rfl,depth_and]
    unfold R
    omega
  have k' := fit (p:=D) (by rw [depth_ex] at s;omega)
  have u : Force.extend Fin.succ Γ Θ :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have m := Force.addContext Θ N
  have bit := (B.map u).smallOutput (b:=0) hk (Row.MP.numMap u nx)
    (Row.MP.numMap u na) (get (d:=0) (.tail _ List.mem_cons_self))
  have ans := body (Force.comp u m) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (bit.map m) (AddSeed.get List.mem_cons_self)
  have out := (mapped (g:=Fin.succ) (ρ:=f) ans size).inlineProof bit.num
  have a := (out.inlineProof (extra R (h.right k'))).inlineProof (h.left k')
  exact pad (src.exE (q:=t.view f p) a (Strong.room s) (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
