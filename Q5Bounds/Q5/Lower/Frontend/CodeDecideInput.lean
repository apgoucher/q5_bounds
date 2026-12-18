import Q5Bounds.Q5.Lower.Frontend.CodeDecideLaw

/-! # Reducing the site decision input to the check of the ground numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Prepared (openBlock shiftSlots telescope)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def numbers (W : Fin n) : HF.Formula n :=
  .all (andF (.imp (.mem 0 W.succ) (number 0)) (.imp (number 0) (.mem 0 W.succ)))

def site : Site 18 := Atoms.site.map (shiftSlots 16 2)

/-- Fresh slots for U and W, respectively. -/
def checked : HF.Formula 18 :=
  andF (named site 0) (andF (numbers 1) (checkAt 0 1))

def family : HF.Formula 16 := telescope 16 2 checked

def scope (Ω : List (HF.Formula 1)) :=
  checked :: (Atoms.context Ω).map (rename (shiftSlots 16 2))

theorem familyDepth : depth family ≤ 1100 := by
  have b : depth (number (0 : Fin 19)) ≤ 1000 := by decide +kernel
  have c : depth (checkAt (0 : Fin 18) 1) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  rw [family,Prepared.telescopeDepth]
  simp only [checked,numbers,named,depth_and,depth]
  omega

variable {Ω : List (HF.Formula 1)}

theorem data (s : SiteInfo Ω) : Foundation.Data (scope Ω) site := by
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (shiftSlots 16 2) (Atoms.context Ω) (scope Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  exact (s.data.map i).map j

theorem input (s : SiteInfo Ω) (h : Pf (Atoms.context Ω) family (2^247))
    (read : Decoder (scope Ω) site 0) (forced : InductiveAt (scope Ω) site 0) :
    DecisionInput Ω := by
  have c : price checked ≤ K := by
    have sm := familyDepth
    rw [family,Prepared.telescopeDepth] at sm
    unfold price K
    omega
  have b : Pf (scope Ω) checked 0 := get List.mem_cons_self
  have live : Pf (scope Ω) (named site 0) (2^246) := pad (b.left c) (by decide)
  have m : Pf (scope Ω) (rename (shiftSlots 16 2) (decisionLaw Atoms.site 0 2))
      (2^247+206) := by
    rw [mapDecision]
    exact law _ _ (data s).order live read forced
  have a : price family+64 ≤ K := by
    have sm := familyDepth
    unfold price K
    omega
  have t : price (decisionLaw Atoms.site 0 2)+64 ≤ K := by
    have sm := lawDepth Atoms.site 0 2
    unfold price K
    omega
  exact pad (openBlock (u:=checked) (m:=2) (v:=decisionLaw Atoms.site 0 2) h m a t)
    (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
