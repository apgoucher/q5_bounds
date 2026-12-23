import Q5Bounds.Q5.Lower.Frontend.CodeRowTableEmit
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause

/-! # Writing the guarded conclusion of a comparison clause

The guard and the row use the same three values. After evaluating
both additions, cut in the strict inequality so that its derivation
and the arithmetic table writer contribute by their maximum height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

open MatrixEval.Table (row)

private def guard (β γ : E) : P :=
  .lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.var 15) β) γ) (.var 14)

theorem Issue.map (p : Issue Γ j z a b h l M v e) (i : Force.extend g Γ Δ) :
    Issue Δ j (g z) (g a) (g b) (g h) (g l) (g M) (g v) e := by
  intro _ _ _ k y r w s u B addr md lt
  exact p (Force.comp i k) y r w s u B addr md lt

private theorem Output.afterSum (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg (.var 15) z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fa : avoids 11 β) (fb : avoids 11 γ)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (issue : Issue Γ j z a b h l M v e)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (first : Pf Γ (plus z a x) 48) (last : Pf Γ (plus x b y) 48)
    (test : Strong.Pf Γ (t.view f (guard β γ)) 0)
    (bound : depth (t.view f (guard β γ)) ≤ 2^245) :
    Fits Γ (t.view f (row j (.var 15) β γ)) (max e (2^231)+2^224+17100) := by
  have total := Tree.add ny last (Tree.add nx first az aa) (ab.raise (by decide : 3 ≤ 4))
  have less := Tree.readLessLong (t:=t) a₀.A total (radius.raise (by decide)) test bound
  let H := HF.Formula.mem y R
  have i := Force.addContext Γ H
  have out := (a₀.map i).atSum hj (AddSeed.extra H nh) (AddSeed.extra H tag) (az.map i) (aa.map i) (ab.map i)
    (by rw [avoids]; decide) fa fb (AddSeed.extra H nx) (AddSeed.extra H ny) (AddSeed.extra H radius.numeric)
    (AddSeed.extra H first) (AddSeed.extra H last) (get List.mem_cons_self) (Issue.map issue i)
  intro size
  refine (less.cut (out size)).enlarge ?_ (by omega)
  change max (max Strong.K (price (H.imp (t.view f (row j (.var 15) β γ))))) Strong.K ≤ Strong.K
  simp only [H,price,Strong.K,depth]
  omega

theorem Output.hit (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg (.var 15) z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fa : avoids 11 β) (fb : avoids 11 γ)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (Trail.Stage.Clause.hit j β γ)) (max e (2^231)+2^224+2^220) := by
  intro size
  let P := t.view f (guard β γ)
  let Q := t.view f (row j (.var 15) β γ)
  let N := Q.imp .bot
  change depth (P.imp Q) ≤ 2^245 at size
  rw [depth] at size
  let cost := max e (2^231)+2^224
  suffices bad : Strong.Pf (N::P::Γ) .bot (cost+24000) by
    have src : Strong.Pf (P::Γ) Q (cost+24100) := by
      refine bad.impI.classical.enlarge ?_ (by omega)
      simp only [price,N,Strong.K,depth]
      omega
    change Strong.Pf Γ (P.imp Q) _
    refine src.impI.enlarge ?_ (by unfold cost; omega)
    simp only [price,Strong.K,depth]
    omega
  have s := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  refine Strong.pad (add (d:=cost+20500) (a₀.A.map s)
    (Values.num s az.numeric) (Values.num s aa.numeric) ?_) (by omega)
  intro Δ i nx first
  have u := Force.comp s i
  refine Strong.pad (add (d:=cost+17101) (a₀.A.map u) (pad nx (by decide))
    (Values.num u ab.numeric) ?_) (by omega)
  intro Θ k ny last
  have twice := Force.comp i k
  have ext := Force.comp u k
  have test := Strong.carry twice (Strong.get (Γ:=N::P::Γ) (p:=P) (d:=0)
    (.tail _ List.mem_cons_self))
  have no := Strong.carry twice (Strong.get (Γ:=N::P::Γ) (p:=N) (d:=0) List.mem_cons_self)
  change Strong.Pf Θ (rename (Fin.succ ∘ Fin.succ) (t.view f (guard β γ))) 0 at test
  rw [Stage.view,Line.rename_comp] at test
  change Strong.Pf Θ (rename (Fin.succ ∘ Fin.succ) ((t.view f (row j (.var 15) β γ)).imp .bot)) 0 at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have label := Values.carry ext tag
  rw [Line.rename_num] at label
  have out := (a₀.map ext).afterSum hj (Values.num ext nh) label
    (az.map ext) (aa.map ext) (ab.map ext) fa fb (radius.map ext) (Issue.map issue ext)
    (pad (Values.num k nx) (by decide)) (pad ny (by decide))
    (pad (Unpair.plusMap k first) (by decide)) (pad last (by decide)) test
    (by have aux : depth (t.view f (guard β γ)) ≤ 2^245 := by change depth P ≤ 2^245; omega
        rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  have answer := out (by
    have aux : depth (t.view f (row j (.var 15) β γ)) ≤ 2^245 := by change depth Q ≤ 2^245; omega
    rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  exact Strong.pad (Strong.ap no answer) (by unfold cost; omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
