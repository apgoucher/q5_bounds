import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissing

/-! # The range guard at a requested substitution row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open DecoderArithmetic.Unpair (before)
open AddSeed (Pf pad)
open SetArithmetic (rename)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {s L u r l c b x y t : Fin n} {ρ : Fin 20 → Fin n}

open Source.Forcing.Arithmetic.Test (numeralF)
open Calc (Tree)
open private Line.rename_num Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {z i a : Fin n}

structure Span (Γ : List (HF.Formula n)) (r z i a x y : Fin n) : Prop where
  nr : Pf Γ (number r) 512
  nz : Pf Γ (number z) 512
  nx : Pf Γ (number x) 512
  ny : Pf Γ (number y) 512
  ni : Pf Γ (number i) 512
  na : Pf Γ (number a) 512
  zero : Pf Γ (numeralF z 0) 24
  first : Pf Γ (plus z x i) 48
  last : Pf Γ (plus i y a) 48
  hit : Pf Γ (.mem a r) 48

theorem Span.map (d : Span Γ r z i a x y) (h : Force.extend g Γ Δ) :
    Span Δ (g r) (g z) (g i) (g a) (g x) (g y) := by
  have zero := DecoderArithmetic.Values.carry h d.zero
  rw [Line.rename_num] at zero
  have first := DecoderArithmetic.Values.carry h d.first
  rw [Line.rename_plus] at first
  have last := DecoderArithmetic.Values.carry h d.last
  rw [Line.rename_plus] at last
  exact ⟨DecoderArithmetic.Values.num h d.nr,
    DecoderArithmetic.Values.num h d.nz,
    DecoderArithmetic.Values.num h d.nx,
    DecoderArithmetic.Values.num h d.ny,
    DecoderArithmetic.Values.num h d.ni,
    DecoderArithmetic.Values.num h d.na,
    zero,
    first,
    last,
    DecoderArithmetic.Values.carry h d.hit⟩

theorem Span.check (d : Span Γ r z i a x y) (A : Base Γ)
    {f : Fin 17 → Fin n} {Z D M h o p q v w j : Fin n} :
    Fits Γ (stage.view (slots (querySlots f L Z j D M h t o x y p q v w) r l c b)
      covers) priceLimit := by
  let σ := slots (querySlots f L Z j D M h t o x y p q v w) r l c b
  let T := Tree Γ stage.slots σ stage.reg
  have v₀ : T (.lit 0) z 0 := .lit d.nz (by decide) d.zero
  have vx : T (.var 13) x 0 := .reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩ d.nx
  have vy : T (.var 21) y 1 := .reg ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ d.ny
  have vr : T (.var 14) r 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ d.nr
  have sum := Tree.add d.na d.last (Tree.add d.ni d.first v₀ vx) vy
  exact (Tree.checkLess (t:=stage) A sum vr d.hit (by decide) (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
