import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderIssue
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Reading the numerical answers below a bounded quantifier

The all-child test specialises its law under the scanner's actual bound.
The one-child test uses transitivity to place the selected witness inside
the same window. Each writes a row at the stack code carried by the law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

open Strong (fit get extra)
open GraphKit (depth_ex depth_and depth_rename)
open Prepared.Tag.Scheme (mapped)
variable {p : P} {d e k : Nat} {u : Fin n}

theorem openWitness {A : HF.Formula (n+1)} (src : Pf Γ (ex A) e)
    (small : depth (ex A) ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ → Pf Δ A 0 →
      Fits Δ (t.view (Fin.succ ∘ f) p) d) :
    Fits Γ (t.view f p) (max e d+48) := by
  intro size
  have body := go (Strong.bind Γ A) (get List.mem_cons_self)
  exact src.exE (q:=t.view f p) (mapped (ρ:=f) (g:=Fin.succ) body size)
    (Strong.room small) (by unfold price Strong.K;omega)

theorem parts {A Q : HF.Formula n} (src : Pf Γ (andF A Q) 0)
    (small : depth (andF A Q) ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ A 0 →
      Pf Δ Q 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f p) (d+48) := by
  intro size
  have j := Force.comp (Force.addContext Γ A) (Force.addContext _ Q)
  have h := go j (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (((h size).inlineProof (extra A (src.right (fit small)))).inlineProof
    (src.left (fit small))) (by omega)

theorem openPair {Q : HF.Formula n}
    (src : Pf Γ (andF (pairF x y i) Q) 0) (small : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (pairF x y i) 0 →
      Pf Δ Q 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f p) (d+3000) := by
  refine Fits.pad (parts (d:=2048+d) src (by rw [depth_and,Row.MP.Tag.size];omega) ?_) (by omega)
  intro Δ e graph rest size
  have n := Row.MP.Witness.Reach.Grow.outputGuard graph.arithmetic
  have h := go (Force.comp e (Force.addContext Δ (number i))) (AddSeed.get List.mem_cons_self)
    (extra _ graph).arithmetic (extra _ rest)
  exact (h size).inlineProof (n.enlarge (by decide) le_rfl)

theorem childMap {o} (g : Fin n → Fin o) (W y a i w : Fin n) :
    rename g (child W y a i w) = child (g W) (g y) (g a) (g i) (g w) := by
  rw [child,Line.rename_ex,Line.rename_and,Line.rename_pair,entryMap]
  rfl

theorem writeChild (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ri : Register t f 10 i)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (child W y a i w) e) :
    Fits Γ (t.view f (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k)))
      (max e (2^232+3000)+48) := by
  refine openWitness (d:=2^232+3000) src ((childSize ..).trans (by decide)) ?_
  intro Δ q left
  refine openPair (d:=2^232) left ((entrySize (by decide) ..).trans (by decide)) ?_
  intro Θ j ns g h
  have r := Force.comp q j
  let f' := Fin.succ ∘ f
  have ai : Tree Θ t.slots f' t.reg (.var 10) i.succ 15 :=
    .reg (ri.map Fin.succ) (num r (AddSeed.pad ni (by decide)))
  have aa : Tree Θ t.slots f' t.reg (.var 7) a.succ 15 :=
    .reg (ra.map Fin.succ) (num r (AddSeed.pad na (by decide)))
  have stack := Tree.node (AddSeed.pad ns (by decide)) (AddSeed.pad g (by decide)) ai aa
  have ans := (B.map r).write (by decide : 1 ≤ 1)
    (.reg (ry.map Fin.succ) (num r (AddSeed.pad ny (by decide)))) stack
    (litTree (num r nw) (Index.liftNum r lab) (by omega))
    (by decide : 6 ≠ 11) ⟨(by decide : 10 ≠ 11),(by decide : 7 ≠ 11)⟩ trivial h
  exact ans

theorem below (B : Frame Γ good W L l M v c t f)
    (ni : AddSeed.Pf Γ (number i) 0) (nu : AddSeed.Pf Γ (number u) 0)
    (su : Small Γ L u (2^227)) (low : Pf Γ (.mem i u) 0) :
    Small Γ L i (2^228) := by
  let R := Probe.ltAt u L
  let V := HF.Formula.mem u L
  let H := HF.Formula.mem i L
  have lt := Probe.ltTo (x:=u) (y:=L) (B.base.facts.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have up := (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof su.lt
  have f' := B.base.facts.map (Force.addContext Γ V)
  have mid := DecoderArithmetic.Difference.trans (x:=i) f'.data f'.difference
    (AddSeed.extra V (AddSeed.pad nu (by decide))) (AddSeed.extra V (AddSeed.pad B.nL (by decide)))
    (extra V low).arithmetic (AddSeed.get List.mem_cons_self)
  have edge := (mid.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof up
  have ok := Small.mkFrom (B.base.facts.map (Force.addContext Γ H))
    (AddSeed.extra H (AddSeed.pad ni (by decide))) (AddSeed.extra H (AddSeed.pad B.nL (by decide)))
    (AddSeed.get List.mem_cons_self)
  exact ⟨ni.enlarge (by decide) (by decide),pad (ok.lt.inlineProof edge) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
