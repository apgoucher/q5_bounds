import Q5Bounds.Q5.Lower.Frontend.CodeRowTableSix
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableHit
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableVarIssue
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoundCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

/-! # The bound-variable clause of all three scans

At depth z a lower index i has the identical code on the two sides.
The guard supplies i < z. The address writer uses the semantic fact
proved at the very pair chosen as the numerical code.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
variable {ρ : Fin 17 → Fin n}

theorem contextAt {f : Fin 17 → Fin n} (i : Force.extend f seeded Γ) :
    MP.Context Γ (f (Recognize.site 2)) := by
  have A := lookupBase.map i
  have G := decoderGround.map i
  exact ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
     fun q h => A.closed q (.tail _ h)⟩

theorem boundUsing (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 3)
    (src : Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v) :
    Fits Γ (t.view f Stage.Clause.bound) remainingPrice := by
  have surf : Surface Γ t f L R z :=
    ⟨pos,radius,l,M,c,v,_,_,_,out,contextAt scope,decoderGround.map scope,src⟩
  refine Fits.pad (surf.index (d:=max (2^232+12000) (2^231)+2^224+2^220+50000)
    arg ?_) (by unfold remainingPrice; decide)
  intro Δ ext lt size
  refine atBoundCode (d:=max (2^232+12000) (2^231)+2^224+2^220)
    (out.A.map ext) (arg.map ext) size ?_
  intro w Θ g e h a nh label na tag tree
  let whole : Force.extend g Γ Θ := Force.comp ext e
  have j := Force.comp scope whole
  have active := out.map whole
  have issue : Issue Θ 0 (g z) a a h (g l) (g M) (g v) (2^232+12000) :=
    (src.map whole).variableIssue (contextAt j) active.A (decoderGround.map j)
      ((paid.map whole).tests _ List.mem_cons_self) (Refl.terms j) na tag (Strong.carry e lt) h
  have safe : avoids 11 (Stage.Clause.bnd (.var 16)) := ⟨trivial, show 16 ≠ (11:Nat) by decide⟩
  have step := active.hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad label (by decide)) (pos.map whole) tree tree safe safe (radius.map whole) issue
  rw [Stage.view,Line.rename_comp]
  exact step (by rw [Stage.view,depth_rename] at size ⊢; exact size)

theorem boundRule (scope : Force.extend ρ seeded Γ) (paid : Paid Γ additional)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (src : Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v) :
    Stage.Test Γ t f L Stage.Clause.bound remainingPrice := by
  intro w Δ g e z a b x y k hz ha _ _ _ _
  have j := Force.comp scope e
  have surf := atSix (out.map e) (radius.map e) (contextAt j) (decoderGround.map j)
    (src.map e) z a b x y k hz
  refine boundUsing j (paid.map e) ((out.map e).six z a b x y k) surf.pos
    surf.radius (i:=a) ?_ (src.map e)
  exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
