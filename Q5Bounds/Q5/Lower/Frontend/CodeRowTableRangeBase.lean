import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Elimination for finite intervals of literal codes

The upper numeral supplies a predecessor at each step. Either
the candidate is that predecessor, or it is strictly smaller.
The resulting exclusions use only the original candidate slot.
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

namespace Range

private theorem descend (A : Base Γ) (hj : j ≤ 11)
    (val : AddSeed.Pf Γ (numeralF x j) 24)
    (eq : Pf Γ (.eq k x) 0) : Pf Γ (numeralF k j) 5000 := by
  have e := A.eq
  have agreement : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => x) (fun _ => k) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) e eq, pad eq (by decide)⟩
  have sm := literalSizeAll (0 : Fin 1) j
  have h := Order.AtRank.congr e (numeralF 0 j) (by unfold Strong.K; omega)
    _ _ agreement (by decide)
  rw [Line.rename_num,Line.rename_num] at h
  exact pad (ap h (val.enlarge (by decide) le_rfl)) (by omega)

theorem excludes (A : Base Γ) (hj : j ≤ 11)
    (val : AddSeed.Pf Γ (numeralF x j) 24)
    (lt : Pf Γ (.mem k x) (2^231))
    (bad : ∀ r, r < j → Pf Γ ((numeralF k r).imp .bot) d) :
    Pf Γ .bot (max d (2^231) + 10000*(j+1)) := by
  induction j generalizing n with
  | zero =>
    rw [numeralF] at val
    have no : Pf Γ ((HF.Formula.mem k x).imp .bot) 26 :=
      (val.allE k).enlarge (of_decide_eq_true rfl) le_rfl
    exact pad (ap no lt) (by omega)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have e := Strong.bind Γ P
    have s := literalSizeAll x (j+1)
    rw [numeralF,depth_ex] at s
    have sm : price P ≤ AddSeed.K := Values.fit (by unfold P; omega)
    have src : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
    have lower := src.left sm
    have route := (AddAdvance.successorTest (AddSeed.pad (src.right sm) (by decide)) k.succ).1
    have split : Pf Δ (orF (.mem k.succ 0) (.eq k.succ 0)) (2^231+1) :=
      ap (route.enlarge (by decide) le_rfl) (carry e lt)
    let L := HF.Formula.mem k.succ 0
    let R := HF.Formula.eq k.succ 0
    have down (r : Nat) (hr : r < j+1) : Pf Δ ((numeralF k.succ r).imp .bot) d := by
      have u := carry e (bad r hr)
      rw [rename,Line.rename_num,rename] at u
      exact u
    have noL : Pf (L::Δ) .bot (max d (2^231) + 10000*(j+1)) :=
      ih (k:=k.succ) (x:=0) (A.map (Force.comp e (Force.addContext Δ L))) (by omega)
        (AddSeed.extra L lower) (get List.mem_cons_self)
        (fun r hr => extra L (down r (by omega)))
    have noR := ap (extra R (down j (by omega)))
      (descend (k:=k.succ) (x:=0) (A.map (Force.comp e (Force.addContext Δ R)))
        (by omega) (AddSeed.extra R lower) (get List.mem_cons_self))
    have elim : Pf Δ .bot (max d (2^231) + 10000*(j+1)+10) :=
      (noR.impI.mp (split.mp noL.impI)).enlarge (of_decide_eq_true rfl) (by omega)
    rw [numeralF] at val
    have v := val.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (v.exE (p:=P) (q:=.bot) elim (Strong.room (by rw [depth_ex]; unfold P; omega))
      (of_decide_eq_true rfl)) (by omega)

theorem below (A : Base Γ) (small : j ≤ lo) (upper : lo ≤ 11)
    (label : AddSeed.Pf Γ (numeralF x lo) 24)
    (lt : Pf Γ (.mem x k) (2^231)) : Pf Γ ((numeralF k j).imp .bot) (2^231+100) := by
  let T := numeralF k j
  have e := Force.addContext Γ T
  have env := (A.map e).facts.data.basis.env
  have no : Deriv (T::Γ) (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp (A.map e).facts.data.basis.reg
  have bad : Pf (T::Γ) .bot (2^231+40) := by
    rcases Nat.lt_or_eq_of_le small with hj|rfl
    · have cycle := literalLess (x:=k) (A.map e) hj (by omega)
        (AddSeed.get List.mem_cons_self) (AddSeed.extra T label)
      exact ((((no.allE x).allE k).mp (extra T lt)).mp cycle).enlarge
        (of_decide_eq_true rfl) (by omega)
    have eq := literalIdentity (y:=k) (A.map e) (by omega)
      (AddSeed.extra T label) (AddSeed.get List.mem_cons_self)
    have move := env.mem eq (env.refl k)
    have v := ap (move.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) (extra T lt)
    exact ((((no.allE k).allE k).mp v).mp v).enlarge (of_decide_eq_true rfl) (by omega)
  have size := literalSizeAll k j
  exact bad.impI.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; unfold T; omega)))
    (by decide)

end Range
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
