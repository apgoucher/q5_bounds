import Q5Bounds.Q5.Lower.Frontend.CodeDecideRead

/-! # Applying numericity to a live forced-inductive family -/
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

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

/-- Retain the otherwise unused name slot of the numericity test. -/
def ind : HF.Formula 2 := LaverWA0.VonNeumannArithmetic.inductiveSet 0

def env (U x : Fin n) : Fin 2 → Fin n := Fin.cases U (fun _ : Fin 1 => x)

def numeric (w : Site n) (p x : Fin n) := tr w p (fun _ : Fin 1 => x) (number 0)

theorem numericDepth (w : Site n) (p x : Fin n) : depth (numeric w p x) ≤ 4086 :=
  (Line.Ground.depth_bound (number 0) p w.carrier w.order w.names
    (fun _ : Fin 1 => x)).trans (by decide +kernel)

theorem atFamily (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (numeric w p x) 512) (a : Pf Γ (named w U) (2^246))
    (family : Pf Γ (tr w p (env U x) ind) (2^247)) :
    Pf Γ (memAt w p x U) (2^247+16) := by
  have b : depth (number (0 : Fin 1)) ≤ B + 4 := by decide +kernel
  have c : depth (ind.imp (.mem 1 0)) ≤ B+4 := by decide +kernel
  have test := Force.allE (u:=ind.imp (.mem 1 0)) b h a
  have l := self L (pad v (by decide))
  have m := Force.mp (e:=2^247) c test (pad v (by decide)) (pad l (by decide)) family
  exact pad m (by decide)

def InductiveAt (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (tr (w.map f) p (env (f U) x) ind) (2^247)

theorem lawDepth (w : Site n) (p x : Fin n) : depth (decisionLaw w p x) ≤ 4096 := by
  have h := numericDepth w p x
  have d := decisionDepth w p x
  unfold numeric at h
  simp only [decisionLaw,valid,named,depth]
  omega

theorem law (p x : Fin n) (L : Laws Γ w) (live : Pf Γ (named w U) (2^246))
    (dec : Decoder Γ w U) (fam : InductiveAt Γ w U) :
    Pf Γ (decisionLaw w p x) (2^247+206) := by
  let Δ := numeric w p x :: named w x :: valid w p :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep
    (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have v : Pf Δ (valid w p) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Δ (numeric w p x) 512 := get List.mem_cons_self
  have l : Pf Δ (named w U) (2^246) := carry i live
  have h : Pf Δ (decision w p x) (2^247+200) := fromMember (Force.Laws.map L i) (dec.map i) v
    (atFamily (Force.Laws.map L i) v a l (fam i p x v))
  apply h.impI.impI.impI.enlarge _ le_rfl
  have s := lawDepth w p x
  simp only [decisionLaw,numeric,price,depth,K] at s ⊢
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
