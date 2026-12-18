import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding

/-! # Choosing a radius large enough for both operands of a row -/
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

private theorem binary {P : HF.Formula (n+1)}
    (a : AddSeed.Pf Γ (ex (andF (number 0) P)) 3000) (small : depth P ≤ 1000)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ P 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  let N := number (0 : Fin (n+1))
  let R := andF N P
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) P))
  have h : Pf Θ R 0 := get List.mem_cons_self
  have u := use j (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have s : depth R ≤ 2000 := by simp only [R,N,depth_and,AddAdvance.numDepth]; omega
  have c := fit (s.trans (show 2000 ≤ 4000 by decide))
  have g := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  have t := a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (t.exE (q:=.bot) (p:=R) g (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by omega)

theorem join (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ (pairF x.succ y.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  have p := A.facts.data.pairAt nx ny
  rw [DecoderArithmetic.Values.value, DecoderArithmetic.Values.asPair] at p
  exact binary p (by rw [MP.Tag.size]; decide) use

open private DecoderArithmetic.Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem add (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ (plus x.succ y.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  have p : AddSeed.Pf Γ (ex (andF (number 0) (plus x.succ y.succ 0))) 3000 :=
    AddSeed.pad (A.facts.data.sum nx ny) (by decide)
  exact binary p (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) use

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
