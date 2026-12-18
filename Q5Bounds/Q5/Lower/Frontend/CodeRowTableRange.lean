import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRangeBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause

/-! # Reading the operation code in a guarded comparison clause

First obtain the exclusions at the original arity by applying each
branch under denial of the goal. These are ordinary formulas and
can follow both of the later literal witnesses under renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra ap carry)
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

variable {k : Fin n} {lo hi : Nat} {p : P}

private theorem contradiction (A : Base Γ) (reg : Tree Γ t.slots f t.reg (.var 20) k 3)
    (hl : lo < hi) (hh : hi ≤ 11)
    (a : Pf Γ (t.view f (.lt (.lit lo) (.var 20))) 0)
    (b : Pf Γ (t.view f (.lt (.var 20) (.lit hi))) 0)
    (sa : depth (t.view f (.lt (.lit lo) (.var 20))) ≤ 2^245)
    (sb : depth (t.view f (.lt (.var 20) (.lit hi))) ≤ 2^245)
    (bad : ∀ i, lo < i → i < hi → Pf Γ ((numeralF k i).imp .bot) d) :
    Pf Γ .bot (max d (2^231)+300000) := by
  let cost := max d (2^231)
  refine pad (chooseLabel (j:=lo) (d:=cost+190000) A (by omega) (by rw [depth]; decide) ?_)
    (by unfold cost; omega)
  intro r Δ g w x nx tx
  change Pf Δ .bot _
  refine pad (chooseLabel (j:=hi) (d:=cost+130000) (A.map w) (by omega) (by rw [depth]; decide) ?_)
    (by omega)
  intro s Θ u v y ny ty
  have j := Force.comp w v
  have C := A.map j
  have ax := Values.carry v tx
  rw [Line.rename_num] at ax
  have l : Tree Θ t.slots ((u ∘ g) ∘ f) t.reg (.lit lo) (u x) 3 :=
    .lit (AddSeed.pad (Values.num v nx) (by decide)) (by omega) (AddSeed.pad ax (by decide))
  have h : Tree Θ t.slots ((u ∘ g) ∘ f) t.reg (.lit hi) y 3 :=
    .lit (AddSeed.pad ny (by decide)) (by omega) (AddSeed.pad ty (by decide))
  have av := carry j a
  have bv := carry j b
  rw [Stage.view,Line.rename_comp] at av bv
  have lt := Tree.readLess (t:=t) C l (reg.map j) av
    (by rw [Stage.view,depth_rename] at sa ⊢; exact sa)
  have gt := Tree.readLess (t:=t) C (reg.map j) h bv
    (by rw [Stage.view,depth_rename] at sb ⊢; exact sb)
  refine pad (Range.excludes (d:=cost+100) C hh (AddSeed.pad ty (by decide)) gt ?_)
    (by unfold cost; omega)
  intro i small
  by_cases low : i ≤ lo
  · exact pad (Range.below C low (by omega) (AddSeed.pad ax (by decide)) lt)
      (by unfold cost; omega)
  have deny := carry j (bad i (by omega) small)
  rw [rename,Line.rename_num,rename] at deny
  exact pad deny (by unfold cost; omega)

theorem rangeOf (A : Base Γ) (reg : Tree Γ t.slots f t.reg (.var 20) k 3)
    (lo hi : Nat) (h₀ : lo < hi) (h₁ : hi ≤ 11)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ j, lo < j → j < hi →
      Pf Δ (numeralF k j) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (Trail.Stage.Clause.range lo hi p)) (max d (2^231) + 2^219) := by
  intro size
  let lower := t.view f (.lt (.lit lo) (.var 20))
  let upper := t.view f (.lt (.var 20) (.lit hi))
  let result := t.view f p
  let deny := result.imp .bot
  let Δ := deny :: upper :: lower :: Γ
  change depth (lower.imp (upper.imp result)) ≤ 2^245 at size
  rw [depth,depth] at size
  have sl : depth lower ≤ 2^245 := by omega
  have sh : depth upper ≤ 2^245 := by omega
  have sr : depth result ≤ 2^245 := by omega
  have e : Force.extend id Γ Δ :=
    Force.comp (Force.addContext Γ lower) (Force.comp (Force.addContext (lower::Γ) upper)
      (Force.addContext (upper::lower::Γ) deny))
  have bad (j : Nat) (jl : lo < j) (jh : j < hi) :
      Pf Δ ((numeralF k j).imp .bot) (d+4) := by
    let tag := numeralF k j
    have u : Force.extend id Γ (tag::Δ) := Force.comp e (Force.addContext Δ tag)
    have no : Pf (tag::Δ) deny 0 := get (.tail _ List.mem_cons_self)
    have out := run u j jl jh (get List.mem_cons_self) sr
    have s := literalSizeAll k j
    exact (ap no out).impI.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; unfold tag; omega)))
      (by omega)
  have bot := contradiction (t:=t) (f:=f) (A.map e) (reg.map e) h₀ h₁
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) sl sh bad
  change Pf Γ (lower.imp (upper.imp result)) _
  refine bot.impI.classical.impI.impI.enlarge ?_ (by omega)
  simp only [price,Strong.K,deny,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
