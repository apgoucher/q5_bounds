import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessAtHead
set_option pp.maxSteps 460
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
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
variable {w' N' σ' i' : Fin n}
/-! # Turning guarded equality of an addition into strict arithmetic order

The forward direction reads the actual existential witness. The converse
opens the numerical gap and reuses its sum with the right endpoint itself.
The test is needed only at numerical heads and their actual successor. -/
open Row.Propositional (law)
section
open DecoderArithmetic
open HistoryAgreement.Graph (Ground)
namespace Rebase
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem smaller (A : Base Γ)
    (ni : Pf Γ (number i) 0) (suc : Pf Γ (successor i j) 0)
    (sum : Pf Γ (plus u j w) 0) (eq : Pf Γ (.eq w v) 0) :
    Pf Γ (.mem u v) 52000 := by
  have C := A.facts
  have h := Difference.reverseSmall C.data C.compare C.difference
    ni.arithmetic suc.arithmetic sum.arithmetic
  let E := C.data.basis.env
  exact (AddSeed.ap (E.mem (E.refl u) (eq.arithmetic (e:=0))) h).enlarge (by decide) (by decide)

theorem forward (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0)
    (h : Checks Γ U D σ p u v) (src : Pf Γ (quantified false U D p σ) 0)
    (no : Pf Γ ((HF.Formula.mem u v).imp .bot) 0) :
    Pf Γ .bot (2^238+80000) := by
  refine pad (withQuantHead (U:=U) (D:=D) (σ:=σ) (p:=p) (d:=0) true (e:=2^238+79000) src ?_) (by decide)
  intro l Θ g e i li ni t
  refine pad (withSuccAt (Q:=.bot) (d:=2^238+78000) (A.map e) ni (by rw [depth]; decide) ?_) (by decide)
  intro Δ a nj succ
  refine pad (withDoubleAt (Q:=.bot) (d:=2^238+74000) (A.map (Force.comp e a)) false
    (Row.MP.numMap (Force.comp e a) nu) nj (by rw [depth]; decide) ?_) (by decide)
  intro Ξ b nw sum
  let k := Force.comp a b
  let r := Force.comp e k
  have si : Pf Ξ (successor i.succ.succ (0 : Fin (l+1)).succ) 0 := carry b succ
  have tx := carry k (show Pf Θ (onHead (g U) (g D) (g p) (g σ) i) 0 from t)
  rw [onHeadMap] at tx

  have sum₀ : Pf Ξ (plus (g u).succ.succ (0 : Fin (l+1)).succ 0) 0 := sum
  have bridge := atHead (u:=(g u).succ.succ) (v:=(g v).succ.succ) (B.map r) (carry r live) (Row.MP.numMap k ni) (Row.MP.numMap b nj)
    nw si sum₀ (carry k li) (h.map r)
  have sa := onHeadSize (g U).succ.succ (g D).succ.succ (g p).succ.succ (g σ).succ.succ i.succ.succ
  have eq := bridge.use tx (by
    change price ((onHead (g U).succ.succ (g D).succ.succ (g p).succ.succ (g σ).succ.succ
      i.succ.succ).imp (.eq 0 (g v).succ.succ)) ≤ K
    simp only [price,K,depth];omega)
  let P := HF.Formula.eq (0 : Fin (l+1+1)) (g v).succ.succ
  have z := smaller (v:=(g v).succ.succ) (u:=(g u).succ.succ)
    (j:=(0 : Fin (l+1)).succ) (w:=0)
    ((A.map r).map (Force.addContext Ξ P)) (extra P (Row.MP.numMap k ni)) (extra P si)
    (extra P sum₀) (get List.mem_cons_self)
  have hh : Pf Ξ ((HF.Formula.mem (g u).succ.succ (g v).succ.succ).imp .bot) 0 := carry r no
  exact pad (ap hh (z.inlineProof eq)) (by decide)

theorem backward (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (h : Checks Γ U D σ p u v) (src : Pf Γ (.mem u v) 0)
    (no : Pf Γ ((quantified false U D p σ).imp .bot) 0) :
    Pf Γ .bot (2^238+80000) := by
  have F := A.facts
  have t := Difference.forward F.data F.difference nu.arithmetic nv.arithmetic src.arithmetic
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^238+13000)
    (t.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    ((Difference.gapSize ..).trans (by decide)) (by rw [depth]; decide) ?_) (by decide)
  intro Δ a ni tail
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^238+12000) tail
    (by rw [depth_ex,depth_and,AddAdvance.succDepth,Unpair.plusDepth];decide) (by rw [depth]; decide) ?_) (by decide)
  intro Θ b suc s
  let j := Force.comp a b
  let i := (0 : Fin (n+1)).succ

  have nt := (Difference.guards (s.arithmetic (e:=48))).2
  have li := Least.liveNum (B.map j) (Row.MP.numMap b ni)
  let L := HF.Formula.mem i U.succ.succ
  let M := number (0 : Fin (n+1+1))
  let e := Force.comp (Force.addContext Θ L) (Force.addContext _ M)
  have fail : Pf (M::L::Θ) .bot (2^238+9000) := by
    let k := Force.comp j e
    have n' := extra M (extra L (Row.MP.numMap b ni))
    have l' : Pf (M::L::Θ) L 0 := get (.tail _ List.mem_cons_self)
    have minus := carry k no
    rw [rename,rename,quantifiedMap] at minus
    have y := quantHeadAt (U:=U.succ.succ) (D:=D.succ.succ) (p:=p.succ.succ) (σ:=σ.succ.succ) (d:=0) false minus l' n'
    have out := atHead (B.map k) (carry k live) n' (j:=0) (get List.mem_cons_self)
      (Row.MP.numMap k nv) (extra M (extra L suc)) (extra M (extra L s)) l' (h.map k)
    have eq := Order.AtRank.refl (k:=K) (by decide) (A.map k).eq v.succ.succ
    have r := out.symm.use eq (by
      change price ((HF.Formula.eq v.succ.succ v.succ.succ).imp
        (onHead U.succ.succ D.succ.succ p.succ.succ σ.succ.succ (0 : Fin (n+1)).succ)) ≤ K
      have q := onHeadSize U.succ.succ D.succ.succ p.succ.succ σ.succ.succ (0 : Fin (n+1)).succ
      simp only [price,K,depth];omega)
    exact pad (ap y r) (by decide)
  exact pad ((fail.inlineProof (extra L (nt.enlarge (show AddSeed.K ≤ K by decide) le_rfl))).inlineProof li)
    (by decide)

end Rebase
end

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

